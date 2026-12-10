import ISDE.Intertwiners.ContinuousPathMarkov
import ISDE.Intertwiners.PositiveObservationLimits
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Evaluate the iterated semigroup tests from §2.5 on continuous
canonical Markov paths. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

/-- A state-space test observed at a deterministic time on the path. -/
noncomputable def pathEvaluationTest (f : C₀(E, ℝ)) (t : Time) : Path E →ᵇ ℝ :=
  f.toBCF.compContinuous ⟨fun p => p t, continuous_id.eval continuous_const⟩

/-- Product of successive tests on the canonical path. Each pair gives
the current test and the waiting time until the next observation. -/
noncomputable def pathObservationProduct (u : Time) (steps : List (C₀(E, ℝ) × Time))
    (terminal : C₀(E, ℝ)) : Path E →ᵇ ℝ :=
  match steps with
  | [] => pathEvaluationTest terminal u
  | (f,t) :: tail => pathEvaluationTest f u * pathObservationProduct (u+t) tail terminal

theorem stronglyMeasurable_pathEvaluationTest (f : C₀(E, ℝ)) (s : Time) :
    StronglyMeasurable[pathFiltration s] (pathEvaluationTest f s) := by
  let X (t : Time) (p : Path E) := p t
  have hs : StronglyMeasurable[pathFiltration s] (fun p : Path E => p s) :=
    Filtration.stronglyAdapted_natural (u := X)
      (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) s
  exact (f.continuous.measurable.comp hs.measurable).stronglyMeasurable

variable {P : MarkovSemigroup E} {μ : Measure (Path E)} [IsFiniteMeasure μ]

private theorem MarkovOnPathPast.condExp_evaluation (h : MarkovOnPathPast P μ) (F : IsFeller P)
    (s t : Time) (f : C₀(E, ℝ)) :
    μ[pathEvaluationTest f (s+t) | pathFiltration s] =ᵐ[μ]
      pathEvaluationTest (F.operator t f) s := by
  have h₀ := (pathEvaluationTest f (s+t)).integrable μ
  have h₁ := (pathEvaluationTest (F.operator t f) s).integrable μ
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) h₀
    (fun _ _ _ => h₁.integrableOn) (fun A hA _ => ?_)
    (stronglyMeasurable_pathEvaluationTest (F.operator t f) s).aestronglyMeasurable
  have hEq := markovOnPathPast_integral h s t A hA f.toBCF
  change (∫ p in A, f (p (s+t)) ∂μ) = ∫ p in A, (∫ y, f y ∂P.kernel t (p s)) ∂μ at hEq
  change (∫ p in A, F.operator t f (p s) ∂μ) = ∫ p in A, f (p (s+t)) ∂μ
  simpa only [F.operator_apply] using hEq.symm

/-- Test the future observation against any bounded continuous functional
measurable at the specified past time. -/
theorem MarkovOnPathPast.integral_mul_evaluation (h : MarkovOnPathPast P μ) (F : IsFeller P)
    (s t : Time) (f : C₀(E, ℝ)) (a : Path E →ᵇ ℝ) (ha : StronglyMeasurable[pathFiltration s] a) :
    (∫ p, a p * f (p (s+t)) ∂μ) = ∫ p, a p * F.operator t f (p s) ∂μ := by
  let b := pathEvaluationTest f (s+t)
  have hInt : Integrable ((⇑a)*(⇑b)) μ := (a*b).integrable μ
  have hac := condExp_mul_of_stronglyMeasurable_left ha hInt (b.integrable μ)
  have hb := h.condExp_evaluation F s t f
  change (∫ p, ((⇑a)*(⇑b)) p ∂μ) = _
  rw [← integral_condExp (pathFiltration.le s)]
  exact integral_congr_ae (hac.trans (hb.mono fun p hp => by
    change a p * μ[b | pathFiltration s] p = _
    exact congrArg (a p * ·) hp))

/-- Conditional expectation of any product of observations, beginning
at or after the conditioning time. -/
theorem MarkovOnPathPast.condExp_observationProduct (h : MarkovOnPathPast P μ) (F : IsFeller P)
    (steps : List (C₀(E, ℝ) × Time)) (terminal : C₀(E, ℝ)) (s u : Time) (hsu : s ≤ u) :
    μ[pathObservationProduct u steps terminal | pathFiltration s] =ᵐ[μ]
      pathEvaluationTest (F.operator (u-s) (observationTest F.operator steps terminal)) s := by
  induction steps generalizing s u with
  | nil =>
    simpa only [pathObservationProduct, observationTest, List.foldr_nil, add_tsub_cancel_of_le hsu]
      using h.condExp_evaluation F s (u-s) terminal
  | cons head tail ih =>
    obtain ⟨f,t⟩ := head
    let a := pathEvaluationTest f u
    let b := pathObservationProduct (u+t) tail terminal
    let g := f * F.operator t (observationTest F.operator tail terminal)
    have hTail := ih u (u+t) le_self_add
    rw [add_tsub_cancel_left] at hTail
    change μ[b | pathFiltration u] =ᵐ[μ]
      pathEvaluationTest (F.operator t (observationTest F.operator tail terminal)) u at hTail
    have hAB : Integrable ((⇑a) * (⇑b)) μ := (a*b).integrable μ
    have hFac := (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_pathEvaluationTest f u) hAB (b.integrable μ)).trans
      (hTail.mono fun p hp => by simp only [Pi.mul_apply]; rw [hp])
    change μ[(⇑a) * (⇑b) | pathFiltration u] =ᵐ[μ] pathEvaluationTest g u at hFac
    change μ[(⇑a) * (⇑b) | pathFiltration s] =ᵐ[μ] pathEvaluationTest (F.operator (u-s) g) s
    exact (condExp_condExp_of_le (pathFiltration.mono hsu) (pathFiltration.le u)).symm.trans
      ((condExp_congr_ae hFac).trans (by
        simpa only [add_tsub_cancel_of_le hsu] using h.condExp_evaluation F s (u-s) g))

/-- At zero the marginal of a mixed path law is its specified initial law. -/
theorem timeLaw_zero_of_pathLaw (Q : PathFamily P) (ν : ProbabilityMeasure E) :
    timeLaw (pathLaw Q ν) 0 = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Q.kernel ∘ₘ ν.toMeasure).map (fun p : Path E => p 0) = ν.toMeasure
  have hm := ContinuousMap.measurable_eval (X := Time) (Y := E) 0
  rw [Measure.map_comp _ _ hm]
  have h : Q.kernel.map (fun p : Path E => p 0) = Kernel.id := by
    ext x B hB
    rw [Kernel.map_apply _ hm, Q.starts, Kernel.id_apply]
  simp [h]

/-- The expectation of the path observations equals the iterated
semigroup expectation against the initial marginal. -/
theorem MarkovOnPathPast.integral_observationProduct (h : MarkovOnPathPast P μ) (F : IsFeller P)
    (ν : Measure E) (hν : μ.map (fun p => p 0) = ν)
    (t : Time) (steps : List (C₀(E, ℝ) × Time)) (terminal : C₀(E, ℝ)) :
    ∫ p, pathObservationProduct t steps terminal p ∂μ =
      ∫ x, F.operator t (observationTest F.operator steps terminal) x ∂ν := by
  have hCond := h.condExp_observationProduct F steps terminal 0 t zero_le
  rw [tsub_zero] at hCond
  calc
    _ = ∫ p, μ[pathObservationProduct t steps terminal | pathFiltration 0] p ∂μ :=
      (integral_condExp (pathFiltration.le 0)).symm
    _ = ∫ p, F.operator t (observationTest F.operator steps terminal) (p 0) ∂μ :=
      integral_congr_ae hCond
    _ = _ := by
      let g := F.operator t (observationTest F.operator steps terminal)
      have hm : (∫ x, g x ∂μ.map (fun p : Path E => p 0)) = ∫ p, g (p 0) ∂μ :=
        integral_map (ContinuousMap.measurable_eval 0).aemeasurable g.continuous.measurable.aestronglyMeasurable
      change (∫ p, g (p 0) ∂μ) = ∫ x, g x ∂ν
      rw [← hm, hν]

end ISDE
