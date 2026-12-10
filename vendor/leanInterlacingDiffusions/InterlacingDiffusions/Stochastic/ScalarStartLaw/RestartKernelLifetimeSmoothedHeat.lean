module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAveragePoisson
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeWeakDerivative

/-! Time-smoothed actual scalar rows solve the classical backward equation
against every bounded measurable terminal test. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- Differentiating the actual fixed-width time average gives the difference
of its two endpoint transition rows. -/
theorem hasDerivAt_timeAverage
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) (x : ℝ) (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ y, ‖g y‖ ≤ C) {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) :
    let u (s : ℝ) := ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
    HasDerivAt (fun s => ∫ r in Ioc s (s+ε), u r) (u (t+ε)-u t) t := by
  let u (s : ℝ) := ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
  have hum : Measurable u := ((hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable).comp
    (measurable_const.prodMk measurable_real_toNNReal)
  have hU (s : ℝ) : ‖u s‖ ≤ C := by
    let μ := F.realTimeKernel R s.toNNReal x
    have hμ : μ univ ≤ 1 := F.realStartKernel_mass_le_one R (x,s.toNNReal)
    let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le μ hμ hC hG
  have hInt (p q : ℝ) : IntervalIntegrable u volume p q := by
    apply IntegrableOn.intervalIntegrable
    exact (integrableOn_const (C := C) isCompact_uIcc.measure_ne_top).mono'
      hum.aestronglyMeasurable (ae_of_all _ hU)
  have hAt (r : ℝ) (hr : 0 < r) : ContinuousAt u r := by
    have h := F.continuousAt_integral_realTimeKernel_bounded R hnull hc x (Real.toNNReal_pos.mpr hr) g hg C hG
    exact h.tendsto.comp (continuous_real_toNNReal.continuousAt (x := r)).tendsto
  have hG' (r : ℝ) (hr : 0 < r) : HasDerivAt (fun v => ∫ q in 0..v, u q) (u r) r :=
    intervalIntegral.integral_hasDerivAt_right (hInt 0 r) hum.aestronglyMeasurable.stronglyMeasurableAtFilter (hAt r hr)
  have hGplus : HasDerivAt (fun v => ∫ q in 0..v+ε, u q) (u (t+ε)) t := by
    have hAdd : HasDerivAt (fun v : ℝ => v+ε) 1 t := (hasDerivAt_id t).add_const ε
    have h := (hG' (t+ε) (add_pos_of_pos_of_nonneg ht hε)).comp t hAdd
    simpa only [Function.comp_def,mul_one] using h
  have hEq (v : ℝ) : (∫ q in Ioc v (v+ε), u q) = (∫ q in 0..v+ε, u q) - ∫ q in 0..v, u q := by
    rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hε)]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hInt 0 v) (hInt v (v+ε))]
  change HasDerivAt (fun s => ∫ r in Ioc s (s+ε), u r) (u (t+ε)-u t) t
  simp_rw [hEq]
  exact hGplus.sub (hG' t ht)

/-- Every positive-time average of fixed nonnegative width is C² in the
interior starting point and has a genuine time derivative equal to its
classical spatial generator. -/
theorem smoothed_realTimeKernel_backward
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) :
    let U (s x : ℝ) := ∫ r in Ioc s (s+ε), ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    ContDiffOn ℝ 2 (U t) I ∧ ∀ x ∈ I,
      HasDerivAt (fun s => U s x) (scalarDiffusionGenerator a b (U t) x) t := by
  let U (s x : ℝ) := ∫ r in Ioc s (s+ε), ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
  have htε : 0 ≤ t+ε := add_nonneg ht.le hε
  have hst : t.toNNReal ≤ (t+ε).toNNReal := Real.toNNReal_mono (le_add_of_nonneg_right hε)
  have h := F.timeAverage_realTimeKernel_poisson R hNull hc hk g hg C hC hG (Real.toNNReal_pos.mpr ht) hst
  simp only [Real.coe_toNNReal _ ht.le,Real.coe_toNNReal _ htε] at h
  refine ⟨h.1,?_⟩
  intro x hx
  change HasDerivAt (fun s => U s x) (scalarDiffusionGenerator a b (U t) x) t
  rw [h.2 hx]
  exact F.hasDerivAt_timeAverage R (fun N _ hN => hNull N hN) hc x g hg C hC hG ht hε

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
