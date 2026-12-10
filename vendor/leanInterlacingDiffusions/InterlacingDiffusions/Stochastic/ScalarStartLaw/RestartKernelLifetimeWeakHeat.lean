module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeUniformTimeLaw

/-! Weak time evolution of the actual killed scalar transition for bounded
Borel initial data, tested against compactly supported interior C² functions. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem integrable_scalarSpeedMeasure_compactSupport
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) {c k : ℝ}
    (hc : c ∈ I) (hk : 0 < k) {f : ℝ → ℝ} (hf : Continuous f)
    (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    Integrable f (scalarSpeedMeasure a b I c k) := by
  let μ := scalarSpeedMeasure a b I c k
  obtain ⟨D,hD⟩ := exists_nnreal_bound_of_compactSupport hf hK
  have hFinite := scalarSpeedMeasure_lt_top_of_compact R hc hk hK hKI
  have hi : IntegrableOn f (tsupport f) μ :=
    (integrableOn_const (C := (D : ℝ)) hFinite.ne).mono' hf.measurable.aestronglyMeasurable
      (ae_of_all _ hD)
  apply (hi.integrable_indicator (isClosed_tsupport f).measurableSet).congr
  exact ae_of_all _ fun x => by
    by_cases h : x ∈ tsupport f
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h]

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- Actual Dynkin evolution remains valid for real starts with the checked
zero extension. A compactly supported interior test is already zero there. -/
theorem integral_realTimeKernel_dynkin (x : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) (t : ℝ≥0) :
    (∫ y, f y ∂F.realTimeKernel R t x) - f x =
      ∫ s in Ioc (0 : ℝ) (t : ℝ),
        ∫ y, scalarDiffusionGenerator a b f y ∂F.realTimeKernel R s.toNNReal x := by
  by_cases hx : x ∈ I
  · have he (s : ℝ≥0) : F.realTimeKernel R s x = F.kernel R (⟨x,hx⟩,s) :=
      F.realStartKernel_apply_of_mem R (x,s) hx
    simp_rw [he]
    exact F.integral_kernel_dynkin R ⟨x,hx⟩ f hf hK hKI t
  · have he (s : ℝ≥0) : F.realTimeKernel R s x = 0 :=
      F.realStartKernel_apply_of_notMem R (x,s) hx
    simp_rw [he,integral_zero_measure,image_eq_zero_of_notMem_tsupport (fun h => hx (hKI h)),sub_zero,
      MeasureTheory.integral_zero]

private theorem integral_kernel_map_bounded_test_speed
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0)
    (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable f (scalarSpeedMeasure a b I c k))
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ x, ‖g x‖ ≤ C) :
    let μ := scalarSpeedMeasure a b I c k
    let K := F.realTimeKernel R t
    Integrable (fun x => g x * ∫ y, f y ∂K x) μ ∧
      (∫ x, ‖g x * ∫ y, f y ∂K x‖ ∂μ) ≤ C * ∫ x, ‖f x‖ ∂μ := by
  let μ := scalarSpeedMeasure a b I c k
  let K := F.realTimeKernel R t
  let : IsFiniteKernel K := F.realTimeKernel_finite R t
  have hMass (x : ℝ) : K x univ ≤ 1 := F.realStartKernel_mass_le_one R (x,t)
  have hRev : Measure.map Prod.swap (μ ⊗ₘ K) = μ ⊗ₘ K := F.speedPairMeasure_swap R hnull hc hk t
  obtain ⟨hInt,hBound⟩ := reversibleKernel_nonnegative_integral_integrable μ K hMass hRev
    (fun y => ‖f y‖) hf.norm hfi.norm (fun _ => norm_nonneg _)
  have hPoint (x : ℝ) : ‖g x * ∫ y, f y ∂K x‖ ≤ C * ∫ y, ‖f y‖ ∂K x := by
    rw [norm_mul]
    exact mul_le_mul (hG x) (norm_integral_le_integral_norm f) (norm_nonneg _) hC
  have hMeas : Measurable (fun x => g x * ∫ y, f y ∂K x) :=
    hg.mul hf.stronglyMeasurable.integral_kernel.measurable
  have hi := (hInt.const_mul C).mono' hMeas.aestronglyMeasurable (ae_of_all _ hPoint)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x, C * ∫ y, ‖f y‖ ∂K x ∂μ := integral_mono hi.norm (hInt.const_mul C) hPoint
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hBound hC

set_option maxHeartbeats 800000 in
/-- The exact weak heat evolution for bounded Borel initial data. The scalar
speed measure may have infinite total mass. The spatial tests and their
generators have compact interior support, so no endpoint flux is assumed. -/
theorem weak_heat_integral
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ x, ‖g x‖ ≤ C)
    (t : ℝ≥0) :
    let μ := scalarSpeedMeasure a b I c k
    let u (s : ℝ≥0) (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R s x
    (∫ x, f x * u t x ∂μ) - (∫ x, f x * g x ∂μ) =
      ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ x, scalarDiffusionGenerator a b f x * u s.toNNReal x ∂μ := by
  let μ := scalarSpeedMeasure a b I c k
  let Lf := scalarDiffusionGenerator a b f
  let Q (p : ℝ → ℝ) (s : ℝ≥0) (x : ℝ) := ∫ y, p y ∂F.realTimeKernel R s x
  obtain ⟨hLf,hLfK,hLfS⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
  have hfi : Integrable f μ := integrable_scalarSpeedMeasure_compactSupport R hc hk hf.continuous hK hKI
  have hLi : Integrable Lf μ := integrable_scalarSpeedMeasure_compactSupport R hc hk hLf hLfK (hLfS.trans hKI)
  have hDynkin (x : ℝ) : Q f t x - f x = ∫ s in Ioc (0 : ℝ) (t : ℝ), Q Lf s.toNNReal x :=
    F.integral_realTimeKernel_dynkin R x f hf hK hKI t
  have hSwap (p : ℝ → ℝ) (hp : Measurable p) (hpi : Integrable p μ) (s : ℝ≥0) :
      (∫ x, p x * Q g s x ∂μ) = ∫ x, g x * Q p s x ∂μ := by
    let K := F.realTimeKernel R s
    let : IsFiniteKernel K := F.realTimeKernel_finite R s
    have hMass (x : ℝ) : K x univ ≤ 1 := F.realStartKernel_mass_le_one R (x,s)
    have hRev : Measure.map Prod.swap (μ ⊗ₘ K) = μ ⊗ₘ K := F.speedPairMeasure_swap R hnull hc hk s
    refine (reversibleKernel_integral_product μ K hMass hRev p g hp hpi hg C hC hG).trans ?_
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm (Q p s x) (g x))
  have hfi' := (F.integral_kernel_map_bounded_test_speed R hnull hc hk t f hf.continuous.measurable hfi g hg C hC hG).1
  have hfg : Integrable (fun x => g x * f x) μ := by
    simpa only [mul_comm] using hfi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hG)
  let ρ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let : IsFiniteMeasure ρ := ⟨by dsimp only [ρ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let D := C * ∫ x, ‖Lf x‖ ∂μ
  let V (s x : ℝ) := g x * Q Lf s.toNNReal x
  have hVm : Measurable (fun p : ℝ × ℝ => V p.1 p.2) := by
    apply (hg.comp measurable_snd).mul
    have hMeas : Measurable (fun q => ∫ y, Lf y ∂F.realStartKernel R q) :=
      hLf.measurable.stronglyMeasurable.integral_kernel.measurable
    exact hMeas.comp (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  have hVi : Integrable (Function.uncurry V) (ρ.prod μ) := by
    apply (integrable_prod_iff hVm.aestronglyMeasurable).mpr
    have hB (s : ℝ) := F.integral_kernel_map_bounded_test_speed R hnull hc hk s.toNNReal Lf
      hLf.measurable hLi g hg C hC hG
    refine ⟨ae_of_all _ (fun s => (hB s).1), ?_⟩
    apply (integrable_const D).mono' hVm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ (fun s => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hB s).2)
  change (∫ x, f x * Q g t x ∂μ) - (∫ x, f x * g x ∂μ) =
    ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ x, Lf x * Q g s.toNNReal x ∂μ
  rw [hSwap f hf.continuous.measurable hfi t]
  calc
    _ = (∫ x, g x * Q f t x ∂μ) - (∫ x, g x * f x ∂μ) := by
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm (f x) (g x))
    _ = ∫ x, g x * (Q f t x - f x) ∂μ := by
      rw [← integral_sub hfi' hfg]
      simp only [mul_sub]
      rfl
    _ = ∫ x, (∫ s in Ioc (0 : ℝ) (t : ℝ), V s x) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change g x * (Q f t x - f x) = ∫ s in Ioc (0 : ℝ) (t : ℝ), V s x
      rw [hDynkin x,← integral_const_mul]
    _ = ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ x, V s x ∂μ := (integral_integral_swap hVi).symm
    _ = _ := by simp_rw [hSwap Lf hLf.measurable hLi]; rfl

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
