import ISDE.Intertwiners.ApproximatePathTightness
import ISDE.Intertwiners.EmbeddedPathLimitTests
import ISDE.Intertwiners.CanonicalMarkovUniqueness

/-! The continuous-path case of the process-convergence argument used in
Theorem 2.30 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ZeroAtInfty ProbabilityTheory

namespace ISDE

variable {S : Type*} {E : ℕ → Type*}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
  [PolishSpace S] [SigmaCompactSpace S]
  [∀ n, TopologicalSpace (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, LocallyCompactSpace (E n)] [∀ n, PolishSpace (E n)]
  {P : MarkovSemigroup S} {Pₙ : ∀ n, MarkovSemigroup (E n)}
  (F : IsFeller P) (Fn : ∀ n, IsFeller (Pₙ n)) (Q : ∀ n, PathFamily (Pₙ n))
  (e : ∀ n, C(E n, S)) (π : ∀ n, C₀(S, ℝ) →L[ℝ] C₀(E n, ℝ))
  (hπ : ∀ n f x, π n f x = f (e n x)) (hApprox : UniformSemigroupApproximation F Fn π)
  (ν : ∀ n, ProbabilityMeasure (E n)) {m : ProbabilityMeasure S}
  (hν : Tendsto (fun n => (ν n).map (e n)) atTop (𝓝 m))

theorem timeLaw_zero_embeddedFinitePathLaw (n : ℕ) :
    timeLaw (embeddedFinitePathLaw Q e ν n) 0 = (ν n).map (e n) := by
  have h := timeLaw_zero_of_pathLaw (Q n) (ν n)
  apply ProbabilityMeasure.toMeasure_injective
  change ((pathLaw (Q n) (ν n)).toMeasure.map (embeddedPath (e n))).map
    (fun p : Path S => p 0) = (ν n).toMeasure.map (e n)
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) (continuous_embeddedPath (e n)).measurable]
  change (pathLaw (Q n) (ν n)).toMeasure.map ((e n) ∘ fun p : Path (E n) => p 0) = _
  rw [← Measure.map_map (e n).continuous.measurable (ContinuousMap.measurable_eval 0)]
  exact congrArg (fun ρ : ProbabilityMeasure (E n) => ρ.toMeasure.map (e n)) h

include hπ hApprox hν in
/-- Weak compact-open convergence to the unique Markov path law with
the given initial probability. The limiting process has continuous paths. -/
theorem exists_embeddedFinitePathLimit_of_semigroupApproximation :
    ∃ μ : ProbabilityMeasure (Path S),
      Tendsto (embeddedFinitePathLaw Q e ν) atTop (𝓝 μ) ∧
      timeLaw μ 0 = m ∧ MarkovOnPathPast P μ.toMeasure := by
  let _ := polishSpace_path S
  let μn := embeddedFinitePathLaw Q e ν
  let K := closure (range μn)
  have hTight := isTightMeasureSet_embeddedFinitePaths_of_semigroupApproximation
    F Fn Q e π hπ hApprox ν hν
  have hK : IsCompact K := isCompact_closure_of_isTightMeasureSet (S := range μn) (by
    convert hTight using 1
    ext μ
    simp [Set.mem_range, μn])
  have hmem : ∀ᶠ n in atTop, μn n ∈ K := Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨μ,_,hμ⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hmem))
  have hStart {ρ : ProbabilityMeasure (Path S)} (hρ : MapClusterPt ρ atTop μn) :
      timeLaw ρ 0 = m := by
    have hCont : Continuous (fun q : ProbabilityMeasure (Path S) => timeLaw q 0) :=
      ProbabilityMeasure.continuous_map (continuous_id.eval continuous_const)
    have hθ : Tendsto (fun n => timeLaw (μn n) 0) atTop (𝓝 m) := by
      simpa only [μn, timeLaw_zero_embeddedFinitePathLaw] using hν
    exact eq_of_nhds_neBot ((hρ.continuousAt_comp hCont.continuousAt).clusterPt.mono hθ)
  have hMarkov {ρ : ProbabilityMeasure (Path S)} (hρ : MapClusterPt ρ atTop μn) :
      MarkovOnPathPast P ρ.toMeasure :=
    markovOnPathPast_of_finiteObservations F
      (embeddedFinitePathLaw_clusterPoint_markov_test F Fn Q e π hπ hApprox ν hρ)
  refine ⟨μ,hK.tendsto_nhds_of_unique_mapClusterPt hmem (fun ρ _ hρ => ?_),hStart hμ,hMarkov hμ⟩
  exact pathProbability_eq_of_markovOnPathPast F (hMarkov hρ) (hMarkov hμ) ((hStart hρ).trans (hStart hμ).symm)

end ISDE
