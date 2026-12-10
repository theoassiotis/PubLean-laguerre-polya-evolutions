module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Bounded continuous tests of the genuine killed one-wall law are
right-continuous in elapsed time, including exact killing at a hit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The strict-lifetime observation tends to its value along any upper
approximation, even when the terminal time equals the killing time. -/
theorem strictLifetimeObservation_tendsto_of_upper
    {f : ℝ≥0 → ℝ} {τ : WithTop ℝ≥0}
    (hf : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → ContinuousAt f t)
    (g : ℝ →ᵇ ℝ) {u : ℕ → ℝ≥0} {t : ℝ≥0}
    (hu : Tendsto u atTop (𝓝 t)) (hut : ∀ n, t ≤ u n) :
    Tendsto (fun n => if (u n : WithTop ℝ≥0) < τ then g (f (u n)) else 0)
      atTop (𝓝 (if (t : WithTop ℝ≥0) < τ then g (f t) else 0)) := by
  by_cases h : (t : WithTop ℝ≥0) < τ
  · rw [ite_eq_left h]
    apply ((g.continuous.continuousAt.comp (hf t h)).tendsto.comp hu).congr'
    have hTime : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ} ∈ 𝓝 t :=
      (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds h
    filter_upwards [hu.eventually hTime] with n hn
    exact (ite_eq_left hn).symm
  · rw [ite_eq_right h]
    apply tendsto_const_nhds.congr
    intro n
    have hn : ¬ (u n : WithTop ℝ≥0) < τ :=
      fun h' => h ((WithTop.coe_le_coe.mpr (hut n)).trans_lt h')
    exact (ite_eq_right hn).symm

namespace OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

theorem norm_integral_realStartKernel_le (q : ℝ × ℝ≥0) (g : ℝ →ᵇ ℝ) :
    ‖∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise q‖ ≤ ‖g‖ := by
  let μ := F.realStartKernel hNull R D L hb hρ hnoise q
  have hμ₀ := F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise q
  let : IsFiniteMeasure μ := ⟨hμ₀.trans_lt ENNReal.one_lt_top⟩
  have hμ : μ.real univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hμ₀
  exact (norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall g.norm_coe_le_norm)).trans (mul_le_of_le_one_right (norm_nonneg _) hμ)

/-- Upper time approximation suffices for the actual killed transition.
This leaves the strict survival convention intact at an exact lifetime. -/
theorem tendsto_integral_realStartKernel_of_upper
    (x : ℝ) (g : ℝ →ᵇ ℝ) {u : ℕ → ℝ≥0} {t : ℝ≥0}
    (hu : Tendsto u atTop (𝓝 t)) (hut : ∀ n, t ≤ u n) :
    Tendsto (fun n => ∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise (x,u n))
      atTop (𝓝 (∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise (x,t))) := by
  classical
  by_cases hx : x ∈ insert wall I
  · let z : ↑(insert wall I : Set ℝ) := ⟨x,hx⟩
    let X := F.actual z
    let A (s : ℝ≥0) : Set Ω := {ω | (s : WithTop ℝ≥0) < X.lifetime ω}
    have hAm (s : ℝ≥0) : MeasurableSet (A s) :=
      measurableSet_lt measurable_const X.lifetime_isStoppingTime.measurable'
    let V (s : ℝ≥0) := (A s).indicator (fun ω => g (X.path s ω))
    have hBound (s : ℝ≥0) (ω : Ω) : ‖V s ω‖ ≤ ‖g‖ := by
      change ‖(A s).indicator (fun ω => g (X.path s ω)) ω‖ ≤ ‖g‖
      by_cases hω : ω ∈ A s
      · rw [indicator_of_mem hω]
        exact g.norm_coe_le_norm (X.path s ω)
      · rw [indicator_of_notMem hω,norm_zero]
        exact norm_nonneg g
    have hVm (s : ℝ≥0) : Measurable (V s) := by
      change Measurable ((A s).indicator (fun ω => g (X.path s ω)))
      exact (g.continuous.measurable.comp (((X.path_adapted s).mono (ℱ.le s)).measurable)).indicator
        (hAm s)
    have hRep (s : ℝ≥0) :
        (∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise (x,s)) =
          ∫ ω, V s ω ∂P := by
      rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,s) hx]
      change (∫ y, g y ∂Measure.map (X.path s) (P.restrict (A s))) = ∫ ω, V s ω ∂P
      rw [integral_map (((X.path_adapted s).mono (ℱ.le s)).measurable.aemeasurable)
        g.continuous.aestronglyMeasurable]
      rw [show V s = (A s).indicator (fun ω => g (X.path s ω)) from rfl,integral_indicator (hAm s)]
    simp_rw [hRep]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => (hVm (u n)).aestronglyMeasurable) (integrable_const ‖g‖)
      (fun n => Eventually.of_forall (hBound (u n)))
    filter_upwards [X.path_push_continuousAt_before_lifetime] with ω hω
    simpa only [V,indicator_apply,A,mem_ofPred_eq] using
      strictLifetimeObservation_tendsto_of_upper (fun s hs => (hω s hs).1) g hu hut
  · have h (s : ℝ≥0) : F.realStartKernel hNull R D L hb hρ hnoise (x,s) = 0 :=
      F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,s) hx
    simp only [h,integral_zero_measure]
    exact tendsto_const_nhds

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
