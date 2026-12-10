import ISDE.Intertwiners.CanonicalObservationLaws
import ISDE.Intertwiners.CanonicalPathConvergence
import ISDE.Intertwiners.FiniteObservationSeparation
import Mathlib.Data.Finset.Sort

/-! Deterministic-time Markov laws on continuous paths are fixed by the
semigroup and their initial marginal. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators NNReal Topology ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [PolishSpace E] [LocallyCompactSpace E]

private theorem exists_observationProduct_of_sorted_list {I : Type*}
    (time : I → Time) (f : I → C₀(E, ℝ)) (i : I) (l : List I)
    (h : (i::l).Pairwise (fun i j => time i ≤ time j)) :
    ∃ steps terminal, ∀ p : Path E, pathObservationProduct (time i) steps terminal p =
      ((i::l).map (fun j => f j (p (time j)))).prod := by
  induction l generalizing i with
  | nil => exact ⟨[],f i,fun p => by simp [pathObservationProduct, pathEvaluationTest]⟩
  | cons j l ih =>
    have hij : time i ≤ time j := (List.pairwise_cons.mp h).1 j (by simp)
    obtain ⟨s,g,he⟩ := ih j (List.pairwise_cons.mp h).2
    refine ⟨(f i,time j-time i)::s,g,fun p => ?_⟩
    change f i (p (time i))*pathObservationProduct (time i+(time j-time i)) s g p = _
    rw [add_tsub_cancel_of_le hij,he]
    rfl

/-- Uniqueness of a continuous canonical Markov law with a prescribed
initial measure and Feller semigroup. -/
theorem pathProbability_eq_of_markovOnPathPast {P : MarkovSemigroup E} (F : IsFeller P)
    {μ ν : ProbabilityMeasure (Path E)}
    (hμ : MarkovOnPathPast P μ.toMeasure) (hν : MarkovOnPathPast P ν.toMeasure)
    (hStart : timeLaw μ 0 = timeLaw ν 0) : μ = ν := by
  classical
  apply pathProbability_ext
  intro I
  apply probabilityMeasure_ext_of_integral_prod_c0
  intro f
  let l : List I := (Finset.univ : Finset I).sort (· ≤ ·)
  have hPair : l.Pairwise (fun i j : I => i.val ≤ j.val) := Finset.pairwise_sort _ _
  have hProd (p : Path E) : (∏ i : I, f i (p i.val)) = (l.map (fun i => f i (p i.val))).prod := by
    rw [← Finset.prod_map_toList]
    exact ((Finset.sort_perm_toList _ _).map _).prod_eq.symm
  let Φ (x : I → E) := ∏ i, f i (x i)
  have hF : Continuous Φ := continuous_finsetProd _ fun _ _ =>
    (f _).continuous.comp (continuous_apply _)
  have hMeas := (continuous_finitePathEvaluation (E := E) I).measurable
  change (∫ x, Φ x ∂(μ.map (finitePathEvaluation I)).toMeasure) =
    ∫ x, Φ x ∂(ν.map (finitePathEvaluation I)).toMeasure
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hMeas.aemeasurable hF.measurable.aestronglyMeasurable,
    integral_map hMeas.aemeasurable hF.measurable.aestronglyMeasurable]
  have hΦ (p : Path E) : Φ (finitePathEvaluation I p) = (l.map (fun i => f i (p i.val))).prod := hProd p
  simp_rw [hΦ]
  cases hl : l with
  | nil => simp
  | cons i tail =>
    rw [hl] at hPair
    obtain ⟨steps,g,hSteps⟩ := exists_observationProduct_of_sorted_list Subtype.val f i tail hPair
    simp_rw [← hSteps]
    have hEq : μ.toMeasure.map (fun p : Path E => p 0) = ν.toMeasure.map (fun p : Path E => p 0) :=
      congrArg ProbabilityMeasure.toMeasure hStart
    rw [hμ.integral_observationProduct F _ hEq, hν.integral_observationProduct F _ rfl]

end ISDE
