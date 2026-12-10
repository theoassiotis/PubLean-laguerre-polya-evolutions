module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeWeakHeat
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeUniformContinuity

/-! The actual time-averaged killed rows and their weak spatial generator. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- Every bounded Borel test of the actual killed kernel is jointly
continuous in interior start and positive time. -/
theorem continuousAt_integral_kernel_bounded
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {t : ℝ≥0} (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    ContinuousAt (fun p : I × ℝ≥0 => ∫ y, g y ∂F.kernel R p) (x,t) := by
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  let q (y : ℝ) := g y/D
  have hq : Measurable q := hg.div_const _
  have hqB (y : ℝ) : ‖q y‖ ≤ 1 := by
    rw [show q y = g y/D by rfl, norm_div, Real.norm_of_nonneg hD.le, div_le_one hD]
    exact (hG y).trans (le_max_left _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [F.kernel_uniform_test_continuity_startTime R hNull x ht (ε/D) (div_pos hε hD)] with p hp
  have h := hp q hq hqB
  simp only [q, integral_div, ← sub_div, norm_div, Real.norm_of_nonneg hD.le] at h
  simpa only [dist_eq_norm] using (div_lt_div_iff_of_pos_right hD).mp h

private theorem norm_integral_realTimeKernel_bounded (t : ℝ≥0) (x : ℝ) {g : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C) :
    ‖∫ y, g y ∂F.realTimeKernel R t x‖ ≤ C := by
  let μ := F.realTimeKernel R t x
  have hμ : μ univ ≤ 1 := F.realStartKernel_mass_le_one R (x,t)
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  exact norm_integral_subprobability_le μ hμ hC hG

/-- A finite positive-time average of an actual bounded Borel row is
continuous in the interior starting coordinate. -/
theorem continuousOn_timeAverage_realTimeKernel
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    {s t : ℝ≥0} (hs : 0 < s) :
    ContinuousOn (fun x => ∫ r in Ioc (s : ℝ) (t : ℝ), ∫ y, g y ∂F.realTimeKernel R r.toNNReal x) I := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun z : I => ∫ r in Ioc (s : ℝ) (t : ℝ), ∫ y, g y ∂F.realTimeKernel R r.toNNReal z.val)
    (𝓝 x) (𝓝 (∫ r in Ioc (s : ℝ) (t : ℝ), ∫ y, g y ∂F.realTimeKernel R r.toNNReal x.val))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · apply Eventually.of_forall
    intro z
    apply Measurable.aestronglyMeasurable
    have hm := (hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable
    exact hm.comp ((measurable_const (a := z.val)).prodMk measurable_real_toNNReal)
  · exact Eventually.of_forall (fun _ => ae_of_all _ (fun r => F.norm_integral_realTimeKernel_bounded R r.toNNReal _ hC hG))
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r.toNNReal := Real.toNNReal_pos.mpr ((NNReal.coe_pos.mpr hs).trans hr.1)
    have hm : ContinuousAt (fun z : I => (z,r.toNNReal)) x := continuous_id.continuousAt.prodMk continuousAt_const
    have hC' := (F.continuousAt_integral_kernel_bounded R hNull x hr0 g hg C hG).tendsto.comp hm.tendsto
    have he (z : I) : F.realTimeKernel R r.toNNReal z.val = F.kernel R (z,r.toNNReal) :=
      F.realStartKernel_apply_of_mem R (z.val,r.toNNReal) z.property
    simpa only [he,Function.comp_def] using hC'

set_option maxHeartbeats 650000 in
/-- For the actual time average from s to t, the local weak generator is
exactly the difference between the two actual rows. This identity packages
both the speed weight and all compact interior test hypotheses. -/
theorem weak_generator_timeAverage
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ x, ‖g x‖ ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let μ := scalarSpeedMeasure a b I c k
    let u (r : ℝ≥0) (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r x
    (∫ x, (scalarDiffusionGenerator a b f x) * (∫ r in Ioc (s : ℝ) (t : ℝ), u r.toNNReal x) ∂μ) =
      ∫ x, f x * (u t x-u s x) ∂μ := by
  let μ := scalarSpeedMeasure a b I c k
  let u (r : ℝ≥0) (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r x
  let Lf := scalarDiffusionGenerator a b f
  obtain ⟨hLf,hLfK,hLfS⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
  have hfi : Integrable f μ := integrable_scalarSpeedMeasure_compactSupport R hc hk hf.continuous hK hKI
  have hLfi : Integrable Lf μ := integrable_scalarSpeedMeasure_compactSupport R hc hk hLf hLfK (hLfS.trans hKI)
  have hu : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal p.2) := by
    have hm : Measurable (fun q => ∫ y, g y ∂F.realStartKernel R q) := hg.stronglyMeasurable.integral_kernel.measurable
    exact hm.comp (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  let H (r x : ℝ) := Lf x * u r.toNNReal x
  let E (r : ℝ) := ∫ x, H r x ∂μ
  have hH : Measurable (Function.uncurry H) := (hLf.measurable.comp measurable_snd).mul hu
  have hInt (J : Set ℝ) (hfin : volume J < ∞) : Integrable (Function.uncurry H) ((volume.restrict J).prod μ) := by
    let : IsFiniteMeasure (volume.restrict J) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((hLfi.comp_snd (volume.restrict J)).mul_bdd hu.aestronglyMeasurable (ae_of_all _ fun p =>
      F.norm_integral_realTimeKernel_bounded R p.1.toNNReal p.2 hC hG))
  have hIntF (r : ℝ≥0) : Integrable (fun x => f x * u r x) μ := by
    have hm : Measurable (fun x : ℝ => u r x) :=
      (hg.stronglyMeasurable.integral_kernel (κ := F.realTimeKernel R r)).measurable
    exact hfi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun x =>
      F.norm_integral_realTimeKernel_bounded R r x hC hG)
  have h0 := F.weak_heat_integral R hnull hc hk f hf hK hKI g hg C hC hG t
  have h1 := F.weak_heat_integral R hnull hc hk f hf hK hKI g hg C hC hG s
  change (∫ x, f x * u t x ∂μ) - (∫ x, f x * g x ∂μ) = ∫ r in Ioc (0 : ℝ) (t : ℝ), E r at h0
  change (∫ x, f x * u s x ∂μ) - (∫ x, f x * g x ∂μ) = ∫ r in Ioc (0 : ℝ) (s : ℝ), E r at h1
  have hPart : (∫ r in Ioc (0 : ℝ) (s : ℝ), E r) + (∫ r in Ioc (s : ℝ) (t : ℝ), E r) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), E r := by
    have hi : IntegrableOn E (Ioc (0 : ℝ) (t : ℝ)) := (hInt _ measure_Ioc_lt_top).integral_prod_left
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl (s : ℝ))) measurableSet_Ioc
      (hi.mono_set (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr hst)))
      (hi.mono_set (Ioc_subset_Ioc_left s.coe_nonneg)),
      Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)]
  change (∫ x, Lf x * (∫ r in Ioc (s : ℝ) (t : ℝ), u r.toNNReal x) ∂μ) = ∫ x, f x * (u t x-u s x) ∂μ
  calc
    _ = ∫ x, (∫ r in Ioc (s : ℝ) (t : ℝ), H r x) ∂μ := by simp only [H, integral_const_mul]
    _ = ∫ r in Ioc (s : ℝ) (t : ℝ), E r := (integral_integral_swap (hInt _ measure_Ioc_lt_top)).symm
    _ = (∫ x, f x * u t x ∂μ) - (∫ x, f x * u s x ∂μ) := by linarith only [h0,h1,hPart]
    _ = _ := by rw [← integral_sub (hIntF t) (hIntF s)]; simp only [mul_sub]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
