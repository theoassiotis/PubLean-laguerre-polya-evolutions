module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedHeat

/-! The normalized time averages recover the actual positive-time row
uniformly over all bounded measurable tests. -/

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

/-- On letting the positive width decrease to zero, normalized averages of
the actual interior kernel recover the actual row in the uniform bounded
test sense. -/
theorem kernel_uniform_test_smoothed_tendsto
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) (x : I) {t : ℝ≥0} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ r in Ioc (t : ℝ) ((t : ℝ)+(h : ℝ)), ∫ y, g y ∂F.kernel R (x,r.toNNReal))/(h : ℝ) -
        ∫ y, g y ∂F.kernel R (x,t)‖ < ε := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp
    (F.kernel_uniform_test_continuity_in_time R hnull hc x ht (ε/2) (by positivity))
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0))) (Metric.ball_mem_nhds 0 hδ)]
    with h hh hBall
  have hPos : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
  have hhδ : (h : ℝ) < δ := by
    simpa only [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg h.coe_nonneg] using hBall
  intro g hg hB
  let u (r : ℝ) := ∫ y, g y ∂F.kernel R (x,r.toNNReal)
  have hu : Measurable u := ((hg.stronglyMeasurable.integral_kernel (κ := F.kernel R)).measurable).comp
    ((measurable_const (a := x)).prodMk measurable_real_toNNReal)
  have hU (r : ℝ) : ‖u r‖ ≤ 1 := by
    let μ := F.kernel R (x,r.toNNReal)
    have hμ : μ univ ≤ 1 := F.kernel_mass_le_one R (x,r.toNNReal)
    let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le μ hμ zero_le_one hB
  let a₀ := (t : ℝ)
  let b₀ := a₀+(h : ℝ)
  have hab : a₀ ≤ b₀ := le_add_of_nonneg_right h.coe_nonneg
  have hInt : IntervalIntegrable u volume a₀ b₀ := by
    apply IntegrableOn.intervalIntegrable
    exact (integrableOn_const (C := (1 : ℝ)) isCompact_uIcc.measure_ne_top).mono'
      hu.aestronglyMeasurable (ae_of_all _ hU)
  have hBound (r : ℝ) (hr : r ∈ uIoc a₀ b₀) : ‖u r-u a₀‖ ≤ ε/2 := by
    rw [uIoc_of_le hab] at hr
    have hr0 : 0 ≤ r := t.coe_nonneg.trans hr.1.le
    have hrBall : r.toNNReal ∈ Metric.ball t δ := by
      rw [Metric.mem_ball,NNReal.dist_eq,Real.coe_toNNReal r hr0,abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
      linarith only [hr.2,hhδ]
    have hTest := (hNear hrBall g hg hB).le
    simpa only [u,a₀,Real.toNNReal_coe] using hTest
  have hBase : u a₀ = ∫ y, g y ∂F.kernel R (x,t) := by simp only [u,a₀,Real.toNNReal_coe]
  rw [← hBase]
  change ‖(∫ r in Ioc a₀ b₀, u r)/(h : ℝ) - u a₀‖ < ε
  have hEq : (∫ r in a₀..b₀, u r)/(h : ℝ) - u a₀ =
      (∫ r in a₀..b₀, u r-u a₀)/(h : ℝ) := by
    rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,intervalIntegral.integral_const,
      show b₀-a₀ = (h : ℝ) by dsimp [b₀]; ring,smul_eq_mul,sub_div]
    field_simp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hBound
  have hLen : |b₀-a₀| = (h : ℝ) := by
    dsimp [b₀]
    rw [add_sub_cancel_left,abs_of_nonneg h.coe_nonneg]
  rw [hLen] at hi
  rw [← intervalIntegral.integral_of_le hab,hEq,norm_div,Real.norm_of_nonneg h.coe_nonneg]
  apply (div_lt_iff₀ hPos).mpr
  exact hi.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hε] : ε/2 < ε) hPos)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
