module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStoppedParameterLaw
public import InterlacingDiffusions.Kernel.CoalescingCDFStopped
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The actual independent scalar endpoint product at a bounded stopping time
with random remaining duration. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def terminalPathArray {n : ℕ} (p : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ))
    (i : Fin n) : ℝ := p.2 i p.1

private theorem measurable_terminalPathArray {n : ℕ} :
    Measurable (terminalPathArray (n := n)) := by
  apply Measurable.of_eval
  intro i
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun t (w : Fin n → ContinuousMap ℝ≥0 ℝ) => w i t)
    (fun w => (w i).continuous)
    (fun t => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)

include hσb hPaths

/-- Products of the actual independent continuous paths give the literal
independent scalar endpoint product at each deterministic duration. -/
theorem globalScalarJointContinuousPathKernel_map_eval
    (q : ℝ≥0 → ℝ → Measure ℝ)
    (hQ : ∀ i x t, Measure.map ((Z i x).path t) P = q t x)
    (x : Fin n → ℝ) (t : ℝ≥0) :
    Measure.map (fun w : Fin n → ContinuousMap ℝ≥0 ℝ => fun i => w i t)
      (globalScalarJointContinuousPathKernel hσ Z x) =
      Measure.pi (fun i => q t (x i)) := by
  rw [globalScalarJointContinuousPathKernel_apply,
    globalScalarJointContinuousPath_product_law hσ hσb Z hPaths]
  rw [Measure.pi_map_pi (fun _ => (ContinuousMap.measurable_eval (Y := ℝ) t).aemeasurable)]
  congr 1
  funext i
  rw [Measure.map_map (ContinuousMap.measurable_eval t) (Z i (x i)).continuousPath_measurable]
  exact hQ i (x i) t

private theorem integral_globalScalarJointContinuousPathKernel_terminal
    (q : ℝ≥0 → ℝ → Measure ℝ)
    (hQ : ∀ i x t, Measure.map ((Z i x).path t) P = q t x)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (p : ℝ≥0 × (Fin n → ℝ)) :
    ∫ w, f (terminalPathArray w) ∂(((Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ
        globalScalarJointContinuousPathKernel hσ Z) p) =
      independentTransitionAction q p.1 f p.2 := by
  let vEval (w : Fin n → ContinuousMap ℝ≥0 ℝ) := fun i => w i p.1
  have hVEval : Measurable vEval := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval p.1).comp (measurable_pi_apply i)
  have hF : Measurable (fun w => f (terminalPathArray w)) := hf.comp measurable_terminalPathArray
  change _ = ∫ z, f z ∂Measure.pi (fun i => q p.1 (p.2 i))
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable]
  change (∫ w, f (vEval w) ∂globalScalarJointContinuousPathKernel hσ Z p.2) = _
  rw [← integral_map hVEval.aemeasurable hf.aestronglyMeasurable,
    globalScalarJointContinuousPathKernel_map_eval hσ hσb Z hPaths q hQ p.2 p.1]

/-- The actual product-transition action of a measurable terminal test is
jointly measurable in the elapsed duration and starting coordinates. -/
theorem measurable_independentTransitionAction_of_globalScalar
    (q : ℝ≥0 → ℝ → Measure ℝ)
    (hQ : ∀ i x t, Measure.map ((Z i x).path t) P = q t x)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (fun p : ℝ≥0 × (Fin n → ℝ) => independentTransitionAction q p.1 f p.2) := by
  simp_rw [← integral_globalScalarJointContinuousPathKernel_terminal hσ hσb Z hPaths q hQ f hf]
  exact (hf.comp measurable_terminalPathArray).stronglyMeasurable.integral_kernel.measurable

variable (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hVector hNull

/-- Conditional terminal integrals on every stopped event use the independent
scalar transition action with the actual stopped vector and actual remaining
time. No continuity of the bounded terminal test is needed. -/
theorem integral_globalScalarAtTerminal_eq_stopped_independentAction
    (q : ℝ≥0 → ℝ → Measure ℝ)
    (hQ : ∀ i x t, Measure.map ((Z i x).path t) P = q t x)
    (x : Fin n → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hCap : ∀ ω, r ω ≤ T)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    ∫ ω in A, f (fun i => (Z i (x i)).path T ω) ∂P =
      ∫ ω in A, independentTransitionAction q (T-r ω) f
        (fun i => (Z i (x i)).path (r ω) ω) ∂P := by
  let δ (ω : Ω) := T-r ω
  let y (ω : Ω) (i : Fin n) := (Z i (x i)).path (r ω) ω
  let W := globalScalarStoppedFuturePath hσ Z x r
  let K : Kernel (ℝ≥0 × (Fin n → ℝ)) (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) :=
    (Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ globalScalarJointContinuousPathKernel hσ Z
  let V := Measure.map (fun ω => (δ ω,y ω)) (P.restrict A)
  let F := f ∘ terminalPathArray
  have hF : Measurable F := hf.comp measurable_terminalPathArray
  have hr₀ : Measurable[hr.measurableSpace] r := by
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      using hr.measurable.untopA
  have hδ : Measurable[hr.measurableSpace] δ := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact measurable_const.sub hr₀
  have hv := hδ.mono hr.measurableSpace_le le_rfl
  have hW : Measurable W := globalScalarStoppedFuturePath_measurable hσ Z x hr
  have hy : Measurable y := by
    apply Measurable.of_eval
    intro i
    have he : Measurable (fun ω => W ω i 0) :=
      (ContinuousMap.measurable_eval 0).comp ((measurable_pi_apply i).comp hW)
    simpa only [W, y, globalScalarStoppedFuturePath_apply, add_zero] using he
  have hLaw : Measure.map (fun ω => (δ ω,W ω)) (P.restrict A) = K ∘ₘ V :=
    globalScalarStoppedFuturePath_parameter_law hσ Z hσb hPaths hVector hNull
      x hr T (ae_of_all _ hCap) δ hδ hA
  have hInt : Integrable F (K ∘ₘ V) :=
    (integrable_const M).mono' hF.aestronglyMeasurable (ae_of_all _ fun p => hM (terminalPathArray p))
  have hOuter : Measurable (fun p => ∫ w, F w ∂K p) :=
    hF.stronglyMeasurable.integral_kernel.measurable
  have hEvalK (p : ℝ≥0 × (Fin n → ℝ)) :
      ∫ w, F w ∂K p = independentTransitionAction q p.1 f p.2 :=
    integral_globalScalarJointContinuousPathKernel_terminal hσ hσb Z hPaths q hQ f hf p
  calc
    _ = ∫ ω, F (δ ω,W ω) ∂(P.restrict A) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      have hsum : r ω + δ ω = T := add_tsub_cancel_of_le (hCap ω)
      change f (fun i => (Z i (x i)).path T ω) = f (fun i => (Z i (x i)).path (r ω + δ ω) ω)
      rw [hsum]
    _ = ∫ w, F w ∂(K ∘ₘ V) := by
      rw [← hLaw, integral_map (hv.prodMk hW).aemeasurable hF.aestronglyMeasurable]
    _ = ∫ p, (∫ w, F w ∂K p) ∂V := by
      rw [Measure.comp_eq_comp_const_apply]
      rw [Kernel.integral_comp (by simpa only [Measure.comp_eq_comp_const_apply] using hInt)]
      simp only [Kernel.const_apply]
    _ = _ := by
      rw [integral_map (hv.prodMk hy).aemeasurable hOuter.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω => hEvalK (δ ω,y ω))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
