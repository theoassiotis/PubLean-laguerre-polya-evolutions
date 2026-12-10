import ISDE.Finite.ScalarTransitionDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Passage from smooth tests of the scalar transition laws to the tail
identity in arXiv:2408.00717v2, §3.2, equation (104). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- The smooth test of a tail distribution associated with a test density `f`. -/
noncomputable def tailTestPrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Iio y, f z

theorem norm_tailTestPrimitive_le {f : ℝ → ℝ} (hf : Integrable f) (y : ℝ) :
    ‖tailTestPrimitive f y‖ ≤ ∫ z, ‖f z‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem hasDerivAt_tailTestPrimitive {f : ℝ → ℝ} (hf : Continuous f)
    (hfi : Integrable f) (y : ℝ) :
    HasDerivAt (tailTestPrimitive f) (f y) y := by
  have he (x : ℝ) : tailTestPrimitive f x = tailTestPrimitive f 0 + ∫ z in (0 : ℝ)..x, f z := by
    have h := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x)
      hfi.integrableOn hfi.integrableOn
    rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio] at h
    exact sub_eq_iff_eq_add'.mp h
  rw [show tailTestPrimitive f = (fun x => tailTestPrimitive f 0 + ∫ z in (0 : ℝ)..x, f z) from funext he]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add _

theorem deriv_tailTestPrimitive {f : ℝ → ℝ} (hf : Continuous f) (hfi : Integrable f) :
    deriv (tailTestPrimitive f) = f :=
  funext fun y => (hasDerivAt_tailTestPrimitive hf hfi y).deriv

theorem contDiff_tailTestPrimitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfi : Integrable f) : ContDiff ℝ ∞ (tailTestPrimitive f) := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun y => (hasDerivAt_tailTestPrimitive hf.continuous hfi y).differentiableAt,
    by simpa only [deriv_tailTestPrimitive hf.continuous hfi] using hf⟩

/-- Fubini pairs the primitive with the upper-tail mass of a finite law. -/
theorem integral_tailTestPrimitive_eq_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ y, tailTestPrimitive f y ∂μ) = ∫ z, f z * (μ (Ioi z)).toReal := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let F : ℝ × ℝ → ℝ := S.indicator (fun p => f p.1)
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hint : Integrable F (volume.prod μ) := by
    have hbase : Integrable (fun p : ℝ × ℝ => f p.1) (volume.prod μ) := by
      simpa only [mul_one] using hf.mul_prod (integrable_const (1 : ℝ) (μ := μ))
    exact hbase.indicator hS
  have hleft (y : ℝ) : ∫ z, F (z, y) = tailTestPrimitive f y := by
    rw [tailTestPrimitive, ← integral_indicator measurableSet_Iio]
    rfl
  have hright (z : ℝ) : ∫ y, F (z, y) ∂μ = f z * (μ (Ioi z)).toReal := by
    change (∫ y, (Ioi z).indicator (fun _ => f z) y ∂μ) = _
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
  calc
    _ = ∫ y, (∫ z, F (z, y)) ∂μ := by simp only [hleft]
    _ = ∫ p, F p ∂volume.prod μ := (integral_prod_symm _ hint).symm
    _ = ∫ z, ∫ y, F (z, y) ∂μ := integral_prod _ hint
    _ = _ := by simp only [hright]

private theorem continuous_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : Continuous (fun z => (μ (Ioi z)).toReal) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hz : z - 1 < z := by linarith
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi (z - 1)) μ :=
    (integrable_const _).integrableOn
  have hc := (hi.continuousOn_Ici_primitive_Ioi z hz.le).continuousAt (Ici_mem_nhds hz)
  simpa only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] using hc

private theorem eqOn_zero_of_integral_smooth_mul {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0))
    (htests : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ioi 0 → (∫ y, f y * g y) = 0) :
    EqOn g (fun _ => 0) (Ioi 0) := by
  intro z hz
  by_contra hz0
  let V : Set ℝ := Ioi 0 ∩ (fun y => g z * g y) ⁻¹' Ioi 0
  have hgz : 0 < g z * g z := mul_self_pos.mpr hz0
  have hAt : ContinuousAt (fun y => g z * g y) z :=
    continuousAt_const.mul ((hg z hz).continuousAt (isOpen_Ioi.mem_nhds hz))
  have hV : V ∈ 𝓝 z := inter_mem (isOpen_Ioi.mem_nhds hz) (hAt (Ioi_mem_nhds hgz))
  obtain ⟨f, hfV, hfComp, hfSmooth, hRange, hfz⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hV
  have hfPos : tsupport f ⊆ Ioi 0 := hfV.trans inter_subset_left
  let H : ℝ → ℝ := fun y => f y * (g z * g y)
  have hHc : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · exact hfSmooth.continuous.continuousAt.mul
        (continuousAt_const.mul ((hg y hy).continuousAt (isOpen_Ioi.mem_nhds hy)))
    · have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) y := continuousAt_const
      have hclosed : IsClosed (tsupport f) := isClosed_closure
      apply hconst.congr_of_eventuallyEq
      filter_upwards [hclosed.isOpen_compl.mem_nhds
        (show y ∈ (tsupport f)ᶜ from fun hy' => hy (hfPos hy'))] with u hu
      simp [H, image_eq_zero_of_notMem_tsupport hu]
  have hHcomp : HasCompactSupport H := hfComp.mul_right
  have hnonneg : 0 ≤ H := by
    intro y
    by_cases hy : f y = 0
    · simp [H, hy]
    · have hyV := hfV (subset_tsupport _ hy)
      exact mul_nonneg (hRange ⟨y, rfl⟩).1 hyV.2.le
  have hne : H z ≠ 0 := by simpa [H, hfz] using hgz.ne'
  have hpos : 0 < ∫ y, H y :=
    integral_pos_of_integrable_nonneg_nonzero hHc (hHc.integrable_of_hasCompactSupport hHcomp)
      hnonneg hne
  have hzero : (∫ y, H y) = 0 := by
    simp_rw [H, mul_left_comm (f _) (g z)]
    rw [integral_const_mul, htests f hfSmooth hfComp hfPos, mul_zero]
  exact (ne_of_gt hpos) hzero

private theorem integrable_mul_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) (hfi : Integrable f)
    (hTail : Continuous (fun z => (μ (Ioi z)).toReal)) :
    Integrable (fun z => f z * (μ (Ioi z)).toReal) := by
  apply hfi.norm.mono' (hf.measurable.mul hTail.measurable).aestronglyMeasurable
  filter_upwards with z
  have h₁ : μ (Ioi z) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have h₂ : (μ (Ioi z)).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h₁
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂ (norm_nonneg (f z))

section ActualKernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Positive-time scalar tails are continuous in the endpoint because the
actual transition law is absolutely continuous. -/
theorem continuous_scalarAffineTransitionTail (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) :
    Continuous (fun z => (scalarAffineTransitionKernel D b T (x : ℝ) (Ioi z)).toReal) := by
  let K := scalarAffineTransitionKernel D b T (x : ℝ)
  have hAC := scalarAffineTransitionKernel_absolutelyContinuous D b x T hT x.coe_nonneg
  let : NullSingletonClass K := ⟨fun y => hAC (measure_singleton y)⟩
  exact continuous_measureReal_Ioi K

/-- The actual kernel expectation is integration against its real-valued
Lebesgue density. -/
theorem integral_scalarAffineTransitionKernel_eq_density (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (f : ℝ → ℝ) :
    ∫ y, f y ∂scalarAffineTransitionKernel D b T (x : ℝ) =
      ∫ y, f y * scalarAffineTransitionDensity D b T hT x y := by
  let p := scalarAffineTransitionDensity D b T hT x
  have hm : Measurable p := (measurable_scalarAffineTransitionDensity D b T hT).comp
    (measurable_const.prodMk measurable_id)
  rw [scalarAffineTransitionKernel_eq_withDensity D b T hT x]
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, ENNReal.toReal_ofReal (scalarAffineTransitionDensity_nonneg D b T hT x y), mul_comm]

/-- The tail in Eq. (104) is the upper tail of the actual scalar kernel. -/
theorem scalarAffineTransitionTail_eq_density (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (z : ℝ) :
    (scalarAffineTransitionKernel D b T (x : ℝ) (Ioi z)).toReal =
      ∫ y in Ioi z, scalarAffineTransitionDensity D b T hT x y := by
  let p := scalarAffineTransitionDensity D b T hT x
  have h := integral_scalarAffineTransitionKernel_eq_density D b T hT x
    ((Ioi z).indicator (fun _ => (1 : ℝ)))
  have he (y : ℝ) : (Ioi z).indicator (fun _ => (1 : ℝ)) y * p y = (Ioi z).indicator p y := by
    by_cases hy : y ∈ Ioi z <;> simp [hy]
  change (∫ y, (Ioi z).indicator (fun _ => (1 : ℝ)) y
      ∂scalarAffineTransitionKernel D b T (x : ℝ)) =
    ∫ y, (Ioi z).indicator (fun _ => (1 : ℝ)) y * p y at h
  simp only [he, integral_indicator measurableSet_Ioi, setIntegral_const, measureReal_def,
    smul_eq_mul, mul_one] at h
  exact h

/-- Signed tests supported in the positive half-line can be exchanged with
integration over the initial-state interval. -/
theorem integral_interval_scalarAffineTransitionKernel_test (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) {f : ℝ → ℝ}
    (hf : Continuous f) (hcomp : HasCompactSupport f) (hsupp : tsupport f ⊆ Ioi 0)
    (hcont : ContinuousOn (fun q : ℝ≥0 × ℝ => scalarAffineTransitionDensity D b T hT q.1 q.2)
      (univ ×ˢ Ioi 0)) :
    Integrable (fun z => f z * ∫ a in (0 : ℝ)..(x : ℝ),
      scalarAffineTransitionDensity D b T hT a.toNNReal z) ∧
    (∫ a in (0 : ℝ)..(x : ℝ), ∫ z, f z ∂scalarAffineTransitionKernel D b T (a.toNNReal : ℝ)) =
      ∫ z, f z * ∫ a in (0 : ℝ)..(x : ℝ), scalarAffineTransitionDensity D b T hT a.toNNReal z := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (x : ℝ))
  let p := scalarAffineTransitionDensity D b T hT
  let F : ℝ × ℝ → ℝ := fun q => f q.2 * p q.1.toNNReal q.2
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hcompact : IsCompact (Icc (0 : ℝ≥0) x ×ˢ tsupport f) := isCompact_Icc.prod hcomp
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (hcont.mono fun q hq => ⟨mem_univ _, hsupp hq.2⟩)
  have hm : Measurable F := (hf.measurable.comp measurable_snd).mul
    ((measurable_scalarAffineTransitionDensity D b T hT).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hbase : Integrable (fun q : ℝ × ℝ => C * ‖f q.2‖) (μ.prod volume) :=
    (integrable_const C).mul_prod hfi.norm
  have hint : Integrable F (μ.prod volume) := by
    apply hbase.mono' hm.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume)).ae
      (self_mem_ae_restrict measurableSet_Ioc)] with q hq
    have ha : q.1.toNNReal ≤ x := Real.toNNReal_le_iff_le_coe.mpr hq.2
    by_cases hz : q.2 ∈ tsupport f
    · dsimp only [F]
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC (q.1.toNNReal, q.2) ⟨⟨bot_le, ha⟩, hz⟩) (norm_nonneg _)
    · simp [F, image_eq_zero_of_notMem_tsupport hz]
  have hSection (z : ℝ) : (∫ a, F (a, z) ∂μ) =
      f z * ∫ a in (0 : ℝ)..(x : ℝ), p a.toNNReal z := by
    rw [intervalIntegral.integral_of_le x.coe_nonneg, ← integral_const_mul]
  refine ⟨by simpa only [hSection] using hint.integral_prod_right, ?_⟩
  rw [intervalIntegral.integral_of_le x.coe_nonneg]
  simp_rw [integral_scalarAffineTransitionKernel_eq_density D b T hT]
  calc
    _ = ∫ q, F q ∂μ.prod volume := (integral_prod _ hint).symm
    _ = ∫ z, ∫ a, F (a, z) ∂μ := integral_prod_symm _ hint
    _ = _ := by simp only [hSection, p]

/-- Joint continuity gives a bound on each compact rectangle and hence
continuity of the spatial density integral. -/
theorem continuousOn_interval_scalarAffineTransitionDensity (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0)
    (hcont : ContinuousOn (fun q : ℝ≥0 × ℝ => scalarAffineTransitionDensity D b T hT q.1 q.2)
      (univ ×ˢ Ioi 0)) :
    ContinuousOn (fun z => ∫ a in (0 : ℝ)..(x : ℝ),
      scalarAffineTransitionDensity D b T hT a.toNNReal z) (Ioi 0) := by
  intro z hz
  have hzp : 0 < z := hz
  let J : Set ℝ := Icc (z / 2) (z + 1)
  have hJ : J ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  have hcompact : IsCompact (Icc (0 : ℝ≥0) x ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (hcont.mono fun q hq => ⟨mem_univ _, (half_pos hzp).trans_le hq.2.1⟩)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun y =>
      ((measurable_scalarAffineTransitionDensity D b T hT).comp
        (continuous_real_toNNReal.measurable.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hJ] with y hy
    apply Eventually.of_forall
    intro a ha
    rw [uIoc_of_le x.coe_nonneg] at ha
    exact hC (a.toNNReal, y) ⟨⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr ha.2⟩, hy⟩
  · exact continuous_const.intervalIntegrable _ _
  · filter_upwards with a _
    have hc : ContinuousOn (fun y => scalarAffineTransitionDensity D b T hT a.toNNReal y) (Ioi 0) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨mem_univ _, hy⟩
    exact hc z hz

/-- A smooth-test equality for the actual affine semigroups determines the
pointwise tail relation, including the upper tail at initial state zero. -/
theorem scalarAffineTail_difference_eq_integral_density
    (D : SourceBrownianBasis 1 Ω P) (bUpper bLower : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ≥0) (c : ℝ)
    (hcont : ContinuousOn (fun q : ℝ≥0 × ℝ => scalarAffineTransitionDensity D bLower T hT q.1 q.2)
      (univ ×ˢ Ioi 0))
    (htest : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioi 0 →
      ((∫ y, tailTestPrimitive f y ∂scalarAffineTransitionKernel D bUpper T (x : ℝ)) -
        ∫ y, tailTestPrimitive f y ∂scalarAffineTransitionKernel D bUpper T 0) =
      c * ∫ a in (0 : ℝ)..(x : ℝ), ∫ y, f y ∂scalarAffineTransitionKernel D bLower T (a.toNNReal : ℝ)) :
    ∀ z > 0, (scalarAffineTransitionKernel D bUpper T (x : ℝ) (Ioi z)).toReal -
      (scalarAffineTransitionKernel D bUpper T 0 (Ioi z)).toReal =
        c * ∫ a in (0 : ℝ)..(x : ℝ), scalarAffineTransitionDensity D bLower T hT a.toNNReal z := by
  let μ₁ := scalarAffineTransitionKernel D bUpper T (x : ℝ)
  let μ₀ := scalarAffineTransitionKernel D bUpper T 0
  let U : ℝ → ℝ := fun z => (μ₁ (Ioi z)).toReal
  let V : ℝ → ℝ := fun z => (μ₀ (Ioi z)).toReal
  let Q : ℝ → ℝ := fun z => ∫ a in (0 : ℝ)..(x : ℝ),
    scalarAffineTransitionDensity D bLower T hT a.toNNReal z
  have hU : Continuous U := continuous_scalarAffineTransitionTail D bUpper T hT x
  have hV : Continuous V := continuous_scalarAffineTransitionTail D bUpper T hT 0
  have hQ : ContinuousOn Q (Ioi 0) :=
    continuousOn_interval_scalarAffineTransitionDensity D bLower T hT x hcont
  let G : ℝ → ℝ := fun z => U z - V z - c * Q z
  have hG : ContinuousOn G (Ioi 0) :=
    (hU.sub hV).continuousOn.sub (continuousOn_const.mul hQ)
  have hZero : EqOn G (fun _ => 0) (Ioi 0) := by
    apply eqOn_zero_of_integral_smooth_mul hG
    intro f hf hcomp hsupport
    have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcomp
    obtain ⟨hfiQ, hswap⟩ :=
      integral_interval_scalarAffineTransitionKernel_test D bLower T hT x
        hf.continuous hcomp hsupport hcont
    have he := htest f hf hcomp hsupport
    change ((∫ y, tailTestPrimitive f y ∂μ₁) - ∫ y, tailTestPrimitive f y ∂μ₀) = _ at he
    rw [integral_tailTestPrimitive_eq_measureReal_Ioi μ₁ hfi,
      integral_tailTestPrimitive_eq_measureReal_Ioi μ₀ hfi, hswap] at he
    have hiU := integrable_mul_measureReal_Ioi μ₁ hf.continuous hfi hU
    have hiV := integrable_mul_measureReal_Ioi μ₀ hf.continuous hfi hV
    have hiSub : Integrable (fun z => f z * U z - f z * V z) := hiU.sub hiV
    have hiQ : Integrable (fun z => c * (f z * Q z)) := hfiQ.const_mul c
    calc
      (∫ z, f z * G z) = ∫ z, (f z * U z - f z * V z) - c * (f z * Q z) := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp only [G]
        ring
      _ = 0 := by
        rw [integral_sub hiSub hiQ, integral_sub hiU hiV, integral_const_mul]
        exact sub_eq_zero.mpr he
  exact fun z hz => sub_eq_zero.mp (hZero hz)

/-- The normalized tail difference gives the sign and exponential prefactor
in equation (104). Use `k = (η/2+N)t` and the two paper drift slopes. -/
theorem neg_integral_density_eq_scalarAffineTail_sub
    (D : SourceBrownianBasis 1 Ω P) (bUpper bLower k : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ≥0) (z : ℝ)
    (h : (scalarAffineTransitionKernel D bUpper T (x : ℝ) (Ioi z)).toReal -
        (scalarAffineTransitionKernel D bUpper T 0 (Ioi z)).toReal =
      Real.exp (-k) * ∫ a in (0 : ℝ)..(x : ℝ), scalarAffineTransitionDensity D bLower T hT a.toNNReal z) :
    -(∫ a in (0 : ℝ)..(x : ℝ), scalarAffineTransitionDensity D bLower T hT a.toNNReal z) =
      Real.exp k * ((∫ y in Ioi z, scalarAffineTransitionDensity D bUpper T hT 0 y) -
        ∫ y in Ioi z, scalarAffineTransitionDensity D bUpper T hT x y) := by
  rw [← scalarAffineTransitionTail_eq_density D bUpper T hT 0 z,
    ← scalarAffineTransitionTail_eq_density D bUpper T hT x z, NNReal.coe_zero, ← neg_sub, h, mul_neg,
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end ActualKernel

end ISDE.Finite
