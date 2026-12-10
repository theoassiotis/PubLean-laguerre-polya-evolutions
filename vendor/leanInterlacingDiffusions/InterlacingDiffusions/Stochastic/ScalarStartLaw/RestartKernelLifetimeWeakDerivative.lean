module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHeatAverage

/-! Positive-time differentiation of the genuine speed-weak heat pairing. -/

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

/-- A bounded measurable test is continuous at positive elapsed times for
each fixed real start, with zero extension outside the open state interval. -/
theorem continuousAt_integral_realTimeKernel_bounded
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) (x : ℝ) {t : ℝ≥0} (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    ContinuousAt (fun r => ∫ y, g y ∂F.realTimeKernel R r x) t := by
  by_cases hx : x ∈ I
  · have he (r : ℝ≥0) : F.realTimeKernel R r x = F.kernel R (⟨x,hx⟩,r) :=
      F.realStartKernel_apply_of_mem R (x,r) hx
    simp_rw [he]
    let D := max C 1
    have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
    let q (y : ℝ) := g y/D
    have hq : Measurable q := hg.div_const _
    have hqB (y : ℝ) : ‖q y‖ ≤ 1 := by
      rw [show q y = g y/D by rfl,norm_div,Real.norm_of_nonneg hD.le,div_le_one hD]
      exact (hG y).trans (le_max_left _ _)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [F.kernel_uniform_test_continuity_in_time R hnull hc ⟨x,hx⟩ ht
      (ε/D) (div_pos hε hD)] with r hr
    have h := hr q hq hqB
    simp only [q,integral_div,← sub_div,norm_div,Real.norm_of_nonneg hD.le] at h
    simpa only [dist_eq_norm] using (div_lt_div_iff_of_pos_right hD).mp h
  · have he (r : ℝ≥0) : F.realTimeKernel R r x = 0 := F.realStartKernel_apply_of_notMem R (x,r) hx
    simp only [he,integral_zero_measure,continuousAt_const]

set_option maxHeartbeats 700000 in
/-- At every positive real time the actual speed-weak heat pairing has the
classical time derivative obtained by moving the scalar generator onto
its compactly supported spatial test. -/
theorem weak_heat_hasDerivAt
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ x, ‖g x‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    let μ := scalarSpeedMeasure a b I c k
    let u (s x : ℝ) := ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
    HasDerivAt (fun s => ∫ x, f x * u s x ∂μ)
      (∫ x, scalarDiffusionGenerator a b f x * u t x ∂μ) t := by
  let μ := scalarSpeedMeasure a b I c k
  let u (s x : ℝ) := ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
  let Lf := scalarDiffusionGenerator a b f
  let V (s : ℝ) := ∫ x, Lf x * u s x ∂μ
  let W (s : ℝ) := ∫ x, f x * u s x ∂μ
  let J := ∫ x, f x * g x ∂μ
  obtain ⟨hLf,hLfK,hLfS⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
  have hLi : Integrable Lf μ := integrable_scalarSpeedMeasure_compactSupport R hc hk hLf hLfK (hLfS.trans hKI)
  have hUm : Measurable (fun p : ℝ × ℝ => u p.1 p.2) := by
    have hm := (hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable
    exact hm.comp (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  let Q (s x : ℝ) := Lf x * u s x
  have hQm : Measurable (Function.uncurry Q) := (hLf.measurable.comp measurable_snd).mul hUm
  have hVm : Measurable V := hQm.stronglyMeasurable.integral_prod_right'.measurable
  have hUb (s x : ℝ) : ‖u s x‖ ≤ C := by
    let η := F.realTimeKernel R s.toNNReal x
    have hη : η univ ≤ 1 := F.realStartKernel_mass_le_one R (x,s.toNNReal)
    let : IsFiniteMeasure η := ⟨hη.trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le η hη hC hG
  have hQb (s x : ℝ) : ‖Q s x‖ ≤ ‖Lf x‖*C := by
    change ‖Lf x*u s x‖ ≤ ‖Lf x‖*C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hUb s x) (norm_nonneg _)
  have hQ (s : ℝ) : Measurable (Q s) := hQm.comp (measurable_const.prodMk measurable_id)
  have hD : Integrable (fun x => ‖Lf x‖*C) μ := hLi.norm.mul_const C
  have hVc : ContinuousAt V t := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖Lf x‖*C)
    · exact Eventually.of_forall fun s => (hQ s).aestronglyMeasurable
    · exact Eventually.of_forall fun s => ae_of_all _ (hQb s)
    · exact hD
    · apply ae_of_all _
      intro x
      have h := F.continuousAt_integral_realTimeKernel_bounded R hnull hc x (Real.toNNReal_pos.mpr ht) g hg C hG
      have h' := h.tendsto.comp (continuous_real_toNNReal.continuousAt (x := t)).tendsto
      exact h'.const_mul (Lf x)
  have hVb (s : ℝ) : ‖V s‖ ≤ ∫ x, ‖Lf x‖*C ∂μ :=
    norm_integral_le_of_norm_le hD (ae_of_all _ (hQb s))
  have hVi : IntervalIntegrable V volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    exact (integrableOn_const (C := ∫ x, ‖Lf x‖*C ∂μ) isCompact_uIcc.measure_ne_top).mono'
      hVm.aestronglyMeasurable (ae_of_all _ hVb)
  have hD' := (intervalIntegral.integral_hasDerivAt_right hVi
    hVm.aestronglyMeasurable.stronglyMeasurableAtFilter hVc).const_add J
  apply hD'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change W s = J + ∫ r in 0..s, V r
  have hS : 0 ≤ s := hs.le
  have h := F.weak_heat_integral R hnull hc hk f hf hK hKI g hg C hC hG s.toNNReal
  change W s - J = ∫ r in Ioc (0 : ℝ) (s.toNNReal : ℝ), V r at h
  rw [Real.coe_toNNReal s hS] at h
  rw [intervalIntegral.integral_of_le hS]
  linarith only [h]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
