import ISDE.Finite.SymmetricCoreMartingaleLimit
import ISDE.Finite.MatrixSpectralNoncollision
import ISDE.Finite.SymmetricGeneratorSmooth

/-! Boundary occupation for an arbitrary solution to the symmetric martingale
problem of Proposition 3.7. -/

open Filter Function Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Interval NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The instantaneous variance of a smooth symmetric scalar test. -/
noncomputable def symmetricTestVariance (q : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ i, (z i * vectorPartial q i z) ^ 2

theorem symmetricTestVariance_nonneg (q : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    0 ≤ symmetricTestVariance q z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_symmetricTestVariance {q : (Fin N → ℝ) → ℝ}
    (hq : ContDiff ℝ 2 q) : Continuous (symmetricTestVariance q) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).mul (vectorPartial_continuous q hq i)).pow 2

theorem hasCompactSupport_symmetricTestVariance {q : (Fin N → ℝ) → ℝ}
    (hqK : HasCompactSupport q) : HasCompactSupport (symmetricTestVariance q) := by
  apply hqK.mono'
  intro z hz
  by_contra h
  exact hz (by simp [symmetricTestVariance, vectorPartial, fderiv_of_notMem_tsupport ℝ h])

private theorem scalar_fderiv_apply (f : ℝ → ℝ) (x v : ℝ) :
    fderiv ℝ f x v = deriv f x * v := by
  rw [← fderiv_apply_one_eq_deriv]
  calc
    _ = fderiv ℝ f x (v • (1 : ℝ)) := by simp
    _ = _ := by simp [mul_comm]

private theorem scalar_second_fderiv_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x v w : ℝ) :
    fderiv ℝ (fderiv ℝ f) x v w = deriv (deriv f) x * (v * w) := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hEq := (h.clm_apply (hasFDerivAt_const (1 : ℝ) x)).fderiv
  change fderiv ℝ (deriv f) x = _ at hEq
  have hOne : deriv (deriv f) x = fderiv ℝ (fderiv ℝ f) x 1 1 := by
    rw [← fderiv_apply_one_eq_deriv, hEq]
    simp
  let L := fderiv ℝ (fderiv ℝ f) x
  change L v w = deriv (deriv f) x * (v * w)
  have he₁ : L v = v • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul v (1 : ℝ)
  have he₂ : L 1 w = w * L 1 1 := by
    simpa only [smul_eq_mul, mul_one] using (L 1).map_smul w (1 : ℝ)
  rw [he₁, _root_.smul_apply, he₂, show L 1 1 = deriv (deriv f) x from hOne.symm]
  simp only [smul_eq_mul]
  ring

private theorem vectorPartial_comp_scalar {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q) (z : Fin N → ℝ) (i : Fin N) :
    vectorPartial (f ∘ q) i z = deriv f (q z) * vectorPartial q i z := by
  have h := ((hf.differentiable (by norm_num) (q z)).hasFDerivAt.comp z
    (hq.differentiable (by norm_num) z).hasFDerivAt).fderiv
  unfold vectorPartial
  rw [h, ContinuousLinearMap.comp_apply, scalar_fderiv_apply]

private theorem vectorSecondPartial_comp_scalar {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q) (z : Fin N → ℝ) (i j : Fin N) :
    vectorSecondPartial (f ∘ q) i j z = deriv f (q z) * vectorSecondPartial q i j z +
      deriv (deriv f) (q z) * (vectorPartial q i z * vectorPartial q j z) := by
  unfold vectorSecondPartial vectorPartial
  simp only [secondFDeriv_comp hf.contDiffAt hq.contDiffAt, scalar_fderiv_apply,
    scalar_second_fderiv_apply hf]
  ring

theorem symmetricGeneratorExtension_comp_scalar (η : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q)
    (hqS : ∀ (σ : Equiv.Perm (Fin N)) z, q (z ∘ σ) = q z) (z : Fin N → ℝ) :
    symmetricGeneratorExtension η (f ∘ q) z =
      deriv f (q z) * symmetricGeneratorExtension η q z +
        (1 / 2 : ℝ) * deriv (deriv f) (q z) * symmetricTestVariance q z := by
  have hcomp (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : (f ∘ q) (x ∘ σ) = (f ∘ q) x := by
    simp only [Function.comp_apply, hqS]
  have h₁ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hleft : Continuous (symmetricGeneratorExtension η (f ∘ q)) :=
    continuous_symmetricGeneratorExtension η _ (hf.comp hq)
  have hright : Continuous (fun z => deriv f (q z) * symmetricGeneratorExtension η q z +
        (1 / 2 : ℝ) * deriv (deriv f) (q z) * symmetricTestVariance q z) :=
    ((h₁.continuous.comp hq.continuous).mul (continuous_symmetricGeneratorExtension η q hq)).add
      ((continuous_const.mul (h₁.continuous_deriv_one.comp hq.continuous)).mul
        (continuous_symmetricTestVariance hq))
  have hInj : ∀ᵐ x : Fin N → ℝ ∂volume, Function.Injective x := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume N
  apply congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ hleft hright) z
  filter_upwards [hInj] with x hx
  rw [symmetricGeneratorExtension_eq_unscaledInteractingGenerator η (f ∘ q) (hf.comp hq) hcomp _ hx,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η q hq hqS _ hx]
  unfold unscaledInteractingGenerator symmetricTestVariance
  simp_rw [← endpoint_vectorPartial_line N _ _ _ ((hf.comp hq).differentiable (by norm_num)).differentiableAt,
    ← endpoint_vectorSecondPartial_line N _ (hf.comp hq),
    ← endpoint_vectorPartial_line N _ _ _ (hq.differentiable (by norm_num)).differentiableAt,
    ← endpoint_vectorSecondPartial_line N _ hq]
  simp_rw [vectorPartial_comp_scalar hf hq, vectorSecondPartial_comp_scalar hf hq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def boundaryOccupationBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def boundaryOccupationProfile (x : ℝ) : ℝ :=
  boundaryOccupationBump x * x

private theorem contDiff_boundaryOccupationProfile : ContDiff ℝ ∞ boundaryOccupationProfile :=
  boundaryOccupationBump.contDiff.mul contDiff_id

private theorem hasCompactSupport_boundaryOccupationProfile : HasCompactSupport boundaryOccupationProfile :=
  boundaryOccupationBump.hasCompactSupport.mul_right

private theorem boundaryOccupationProfile_eq_id :
    boundaryOccupationProfile =ᶠ[𝓝 (0 : ℝ)] fun x => x := by
  filter_upwards [boundaryOccupationBump.eventuallyEq_one] with x hx
  change boundaryOccupationBump x = 1 at hx
  simp [boundaryOccupationProfile, hx]

private theorem boundaryOccupationProfile_zero : boundaryOccupationProfile 0 = 0 := by
  simp [boundaryOccupationProfile]

private theorem boundaryOccupationProfile_first_zero :
    deriv boundaryOccupationProfile 0 = 1 := by
  rw [boundaryOccupationProfile_eq_id.deriv_eq]
  exact deriv_id (x := (0 : ℝ))

private theorem boundaryOccupationProfile_second_zero :
    deriv (deriv boundaryOccupationProfile) 0 = 0 := by
  rw [boundaryOccupationProfile_eq_id.deriv.deriv_eq]
  simp

private theorem notMem_tsupport_boundaryOccupationProfile {x : ℝ} (hx : 2 < |x|) :
    x ∉ tsupport boundaryOccupationProfile := by
  intro h
  have he : x ∈ tsupport (boundaryOccupationBump : ℝ → ℝ) := tsupport_mul_subset_left h
  rw [boundaryOccupationBump.tsupport_eq] at he
  exact hx.not_ge (by simpa [Metric.mem_closedBall, Real.dist_eq, boundaryOccupationBump] using he)

private noncomputable def boundaryOccupationScale (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem boundaryOccupationScale_pos (n : ℕ) : 0 < boundaryOccupationScale n := by
  unfold boundaryOccupationScale
  positivity

private noncomputable def boundaryOccupationTest (n : ℕ) (x : ℝ) : ℝ :=
  (boundaryOccupationScale n)⁻¹ * boundaryOccupationProfile (boundaryOccupationScale n * x)

private theorem contDiff_boundaryOccupationTest (n : ℕ) : ContDiff ℝ ∞ (boundaryOccupationTest n) :=
  contDiff_const.mul (contDiff_boundaryOccupationProfile.comp (contDiff_const.mul contDiff_id))

private theorem deriv_boundaryOccupationTest (n : ℕ) (x : ℝ) :
    deriv (boundaryOccupationTest n) x = deriv boundaryOccupationProfile (boundaryOccupationScale n * x) := by
  set a := boundaryOccupationScale n
  have ha : a ≠ 0 := (boundaryOccupationScale_pos n).ne'
  have hlin (y : ℝ) : HasDerivAt (fun t => a * t) a y := by
    simpa using (hasDerivAt_id' y).const_mul a
  have hd := ((contDiff_boundaryOccupationProfile.differentiable (by norm_num) (a * x)).hasDerivAt.comp
    x (hlin x)).const_mul a⁻¹
  change deriv (fun y => a⁻¹ * (boundaryOccupationProfile ∘ fun t => a * t) y) x = _
  rw [hd.deriv]
  field_simp

private theorem deriv_deriv_boundaryOccupationTest (n : ℕ) (x : ℝ) :
    deriv (deriv (boundaryOccupationTest n)) x =
      boundaryOccupationScale n * deriv (deriv boundaryOccupationProfile) (boundaryOccupationScale n * x) := by
  rw [show deriv (boundaryOccupationTest n) = fun y =>
    deriv boundaryOccupationProfile (boundaryOccupationScale n * y) from funext (deriv_boundaryOccupationTest n)]
  set a := boundaryOccupationScale n
  have hlin (y : ℝ) : HasDerivAt (fun t => a * t) a y := by
    simpa using (hasDerivAt_id' y).const_mul a
  have hs : ContDiff ℝ 1 (deriv boundaryOccupationProfile) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) boundaryOccupationProfile from
      contDiff_boundaryOccupationProfile.of_le (by norm_num))).2.2
  have hd := ((hs.differentiable (by norm_num) (a * x)).hasDerivAt.comp x (hlin x))
  change deriv (fun y => (deriv boundaryOccupationProfile ∘ fun t => a * t) y) x = _
  rw [hd.deriv]
  ring

private theorem boundaryOccupationTest_eventually (x : ℝ) :
    ∀ᶠ n in atTop, boundaryOccupationTest n x = 0 ∧
      deriv (boundaryOccupationTest n) x = (if x = 0 then 1 else 0) ∧
      deriv (deriv (boundaryOccupationTest n)) x = 0 := by
  by_cases hx : x = 0
  · simp [hx, boundaryOccupationTest, boundaryOccupationProfile_zero, deriv_boundaryOccupationTest,
      boundaryOccupationProfile_first_zero, deriv_deriv_boundaryOccupationTest,
      boundaryOccupationProfile_second_zero]
  · have ht : Tendsto boundaryOccupationScale atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_gt_atTop (2 / |x|)] with n hn
    have hlarge : 2 < |boundaryOccupationScale n * x| := by
      rw [abs_mul, abs_of_pos (boundaryOccupationScale_pos n)]
      exact (div_lt_iff₀ (abs_pos.mpr hx)).mp hn
    have hθ := notMem_tsupport_boundaryOccupationProfile hlarge
    have h₁ := deriv_of_notMem_tsupport hθ
    have h₂ := deriv_of_notMem_tsupport (fun he => hθ (tsupport_deriv_subset he))
    simp [boundaryOccupationTest, deriv_boundaryOccupationTest, deriv_deriv_boundaryOccupationTest,
      image_eq_zero_of_notMem_tsupport hθ, h₁, h₂, hx]

private theorem boundaryOccupationScalars_bound :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ n x, ‖boundaryOccupationTest n x‖ ≤ A ∧
      ‖deriv (boundaryOccupationTest n) x‖ ≤ B ∧
      ‖deriv (deriv (boundaryOccupationTest n)) x‖ * |x| ≤ C := by
  have h₁ : ContDiff ℝ 1 (deriv boundaryOccupationProfile) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) boundaryOccupationProfile from
      contDiff_boundaryOccupationProfile.of_le (by norm_num))).2.2
  obtain ⟨A, hA⟩ := hasCompactSupport_boundaryOccupationProfile.exists_bound_of_continuous
    contDiff_boundaryOccupationProfile.continuous
  obtain ⟨B, hB⟩ := hasCompactSupport_boundaryOccupationProfile.deriv.exists_bound_of_continuous h₁.continuous
  have hKC : HasCompactSupport (fun x : ℝ => deriv (deriv boundaryOccupationProfile) x * x) :=
    hasCompactSupport_boundaryOccupationProfile.deriv.deriv.mul_right
  obtain ⟨C, hC⟩ := hKC.exists_bound_of_continuous (h₁.continuous_deriv_one.mul continuous_id)
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨A, B, C, h0, fun n x => ?_⟩
  have hs : 1 ≤ boundaryOccupationScale n := by unfold boundaryOccupationScale; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hi : ‖(boundaryOccupationScale n)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (boundaryOccupationScale_pos n))]
    exact inv_le_one_of_one_le₀ hs
  rw [boundaryOccupationTest, deriv_boundaryOccupationTest, deriv_deriv_boundaryOccupationTest, norm_mul, norm_mul]
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hi).trans (hA _), hB _, ?_⟩
  have he : ‖boundaryOccupationScale n‖ * |x| = ‖boundaryOccupationScale n * x‖ := by
    rw [norm_mul, Real.norm_eq_abs x]
  rw [mul_comm ‖boundaryOccupationScale n‖, mul_assoc, he, ← norm_mul]
  exact hC _

/-- A nonnegative symmetric test has nonnegative extended generator on its
zero set in the closed chamber. -/
theorem symmetricGeneratorExtension_nonneg_of_zero (η : ℝ)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hqK : HasCompactSupport q)
    (hqS : ∀ (σ : Equiv.Perm (Fin N)) z, q (z ∘ σ) = q z)
    (hqNonneg : ∀ z : WFin N, 0 ≤ q z.val) (z : WFin N) (hz : q z.val = 0) :
    0 ≤ symmetricGeneratorExtension η q z.val := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let v := finiteSymmetricTestC0 q hq.continuous hqK
  let L := symmetricGeneratorC0 η q (hq.of_le (by simp)) hqS hqK
  let ev : C₀(WFin N, ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun u => u z
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : C₀(WFin N, ℝ) →ₗ[ℝ] ℝ).mkContinuous 1
      fun u => by
        change ‖u.toBCF z‖ ≤ 1 * ‖u‖
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact u.toBCF.norm_coe_le_norm z
  have h : Tendsto (fun t : Time => (t:ℝ)⁻¹ • (F.operator t v - v)) (𝓝[>] 0) (𝓝 L) :=
    finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hq hqS hqK
  have hD := (ev.continuous.tendsto L).comp h
  change 0 ≤ ev L
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hD
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 ≤ (t:ℝ)⁻¹ * (F.operator t v z - v z)
  rw [show v z = 0 from hz, sub_zero, F.operator_apply]
  exact mul_nonneg (inv_nonneg.mpr t.coe_nonneg) (integral_nonneg fun y => hqNonneg y)

private noncomputable def boundaryHorizonMeasure (T : Time) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))

private noncomputable instance (T : Time) : IsFiniteMeasure (boundaryHorizonMeasure T) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := (T : ℝ)))).trans_lt
    (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne

private theorem continuous_boundaryHorizonRow :
    Continuous (fun p : ℝ × Path (WFin N) => (p.2 p.1.toNNReal).val) :=
  continuous_subtype_val.comp
    (continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))

private theorem integral_symmetricGeneratorExtension_of_martingaleProblem {η : ℝ}
    {x : WFin N} {μ : ProbabilityMeasure (Path (WFin N))}
    (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfK : HasCompactSupport f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z) (T : Time) :
    (∫ p : ℝ × Path (WFin N), symmetricGeneratorExtension η f (p.2 p.1.toNNReal).val
      ∂(boundaryHorizonMeasure T).prod μ.toMeasure) =
       ∫ p, f (p T).val - f (p 0).val ∂μ.toMeasure := by
  let ν := boundaryHorizonMeasure T
  let L := symmetricGeneratorExtension η f
  let G : ℝ × Path (WFin N) → ℝ := fun p => L (p.2 p.1.toNNReal).val
  let V (p : Path (WFin N)) := f (p T).val - f (p 0).val
  let P := μ.toMeasure
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hL := continuous_symmetricGeneratorExtension η f hf₂
  obtain ⟨C,hC⟩ := (hasCompactSupport_symmetricGeneratorExtension η f hf₂ hfS hfK).exists_bound_of_continuous hL
  have hG : Integrable G (ν.prod P) :=
    (integrable_const C).mono' (hL.comp continuous_boundaryHorizonRow).measurable.aestronglyMeasurable
      (.of_forall fun p => hC _)
  have hJ : Integrable (fun p : Path (WFin N) => ∫ r, G (r,p) ∂ν) P :=
    hG.swap.integral_prod_left
  obtain ⟨A,hA⟩ := hfK.exists_bound_of_continuous hf.continuous
  have hV : Integrable V P := by
    apply (integrable_const (A+A)).mono'
    · have h (t : Time) : AEStronglyMeasurable (fun p : Path (WFin N) => f (p t).val) P :=
        (hf.continuous.comp (continuous_subtype_val.comp (continuous_eval_const t))).measurable.aestronglyMeasurable
      exact (h T).sub (h 0)
    · exact .of_forall fun p => (norm_sub_le _ _).trans (add_le_add (hA _) (hA _))
  have hM := (hMP.2 f hf hfK hfS).setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hM
  have hM0 : symmetricCoreResidual η f 0 = fun _ => 0 := by
    funext p
    simp [symmetricCoreResidual]
  rw [hM0, integral_zero] at hM
  have hMeq (p : Path (WFin N)) : symmetricCoreResidual η f T p = V p - (∫ r, G (r,p) ∂ν) := by
    change _ = V p - ∫ r in Ioc 0 (T:ℝ), L (p r.toNNReal).val
    simp only [symmetricCoreResidual, intervalIntegral.integral_of_le T.coe_nonneg]
    rfl
  simp_rw [hMeq] at hM
  rw [integral_sub hV hJ, ← integral_prod_symm _ hG] at hM
  exact (sub_eq_zero.mp hM.symm).symm

set_option maxHeartbeats 1600000 in
/-- A nonnegative smooth symmetric observable with variance bounded by its
value has zero generator for almost every time and path on its zero set. -/
theorem ae_symmetricGeneratorExtension_zero_of_symmetricMartingaleProblem
    {η : ℝ} {x : WFin N} {μ : ProbabilityMeasure (Path (WFin N))}
    (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hqK : HasCompactSupport q)
    (hqS : ∀ (σ : Equiv.Perm (Fin N)) z, q (z ∘ σ) = q z)
    (hqNonneg : ∀ z : WFin N, 0 ≤ q z.val)
    (C : ℝ) (hC : 0 ≤ C)
    (hqV : ∀ z : WFin N, symmetricTestVariance q z.val ≤ C * q z.val)
    (T : Time) :
    ∀ᵐ p : ℝ × Path (WFin N) ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).prod μ.toMeasure,
      q (p.2 p.1.toNNReal).val = 0 →
        symmetricGeneratorExtension η q (p.2 p.1.toNNReal).val = 0 := by
  let ν := boundaryHorizonMeasure T
  let P := μ.toMeasure
  let Z (p : ℝ × Path (WFin N)) := p.2 p.1.toNNReal
  let V := symmetricTestVariance q
  let f (n : ℕ) := boundaryOccupationTest n ∘ q
  let G (n : ℕ) (p : ℝ × Path (WFin N)) := symmetricGeneratorExtension η (f n) (Z p).val
  let L (p : ℝ × Path (WFin N)) := if q (Z p).val = 0 then symmetricGeneratorExtension η q (Z p).val else 0
  let F (n : ℕ) (w : Path (WFin N)) := f n (w T).val - f n (w 0).val
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := (contDiff_boundaryOccupationTest n).comp hq
  have hfK (n : ℕ) : HasCompactSupport (f n) := by
    apply hqK.mono'
    intro z hz
    by_contra h
    have hqz := image_eq_zero_of_notMem_tsupport h
    exact hz (by simp [f, boundaryOccupationTest, hqz, boundaryOccupationProfile_zero])
  have hfS (n : ℕ) (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : f n (z ∘ σ) = f n z := by
    simp only [f, Function.comp_apply, hqS]
  have hq₂ : ContDiff ℝ 2 q := hq.of_le (by simp)
  obtain ⟨A, B, D, hD, hABD⟩ := boundaryOccupationScalars_bound
  obtain ⟨Bq, hBq⟩ := (hasCompactSupport_symmetricGeneratorExtension η q hq₂ hqS hqK).exists_bound_of_continuous
    (continuous_symmetricGeneratorExtension η q hq₂)
  have hF_m (n : ℕ) : AEStronglyMeasurable (F n) P := by
    have h (t : Time) : AEStronglyMeasurable (fun p : Path (WFin N) => f n (p t).val) P :=
      ((hf n).continuous.comp (continuous_subtype_val.comp (continuous_eval_const t))).measurable.aestronglyMeasurable
    exact (h T).sub (h 0)
  have hF_b (n : ℕ) (w : Path (WFin N)) : ‖F n w‖ ≤ A + A :=
    (norm_sub_le _ _).trans (add_le_add (hABD _ _).1 (hABD _ _).1)
  have hF_l (w : Path (WFin N)) : Tendsto (fun n => F n w) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [boundaryOccupationTest_eventually (q (w T).val),
      boundaryOccupationTest_eventually (q (w 0).val)] with n hT h0
    simp [F, f, hT.1, h0.1]
  have hF_t : Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ)) (fun _ => A + A)
        (Eventually.of_forall hF_m) (Eventually.of_forall fun n => Eventually.of_forall (hF_b n))
        (integrable_const _) (Eventually.of_forall hF_l))
  have hG_m (n : ℕ) : AEStronglyMeasurable (G n) (ν.prod P) :=
    ((continuous_symmetricGeneratorExtension η (f n) ((hf n).of_le (by simp))).comp
      continuous_boundaryHorizonRow).measurable.aestronglyMeasurable
  have hG_b (n : ℕ) (p : ℝ × Path (WFin N)) : ‖G n p‖ ≤ B * Bq + (1 / 2 : ℝ) * C * D := by
    change ‖symmetricGeneratorExtension η (f n) (Z p).val‖ ≤ _
    rw [symmetricGeneratorExtension_comp_scalar η ((contDiff_boundaryOccupationTest n).of_le (by simp)) hq₂ hqS]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply add_le_add (mul_le_mul ((hABD _ _).2.1) (hBq _) (norm_nonneg _)
      ((norm_nonneg _).trans (hABD n (q (Z p).val)).2.1))
    have hb : ‖V (Z p).val‖ ≤ C * |q (Z p).val| := by
      rw [Real.norm_of_nonneg (symmetricTestVariance_nonneg _ _), abs_of_nonneg (hqNonneg _)]
      exact hqV _
    calc
      _ ≤ (1 / 2 : ℝ) * ‖deriv (deriv (boundaryOccupationTest n)) (q (Z p).val)‖ *
          (C * |q (Z p).val|) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 / 2 : ℝ) * C * (‖deriv (deriv (boundaryOccupationTest n)) (q (Z p).val)‖ *
          |q (Z p).val|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hABD _ _).2.2 (by positivity)
  have hG_l (p : ℝ × Path (WFin N)) : Tendsto (fun n => G n p) atTop (𝓝 (L p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [boundaryOccupationTest_eventually (q (Z p).val)] with n hn
    change L p = symmetricGeneratorExtension η (f n) (Z p).val
    rw [symmetricGeneratorExtension_comp_scalar η ((contDiff_boundaryOccupationTest n).of_le (by simp)) hq₂ hqS,
      hn.2.1, hn.2.2]
    by_cases hp : q (Z p).val = 0 <;> simp [L, hp]
  have hG_t : Tendsto (fun n => ∫ p, G n p ∂ν.prod P) atTop (𝓝 (∫ p, L p ∂ν.prod P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B * Bq + (1 / 2 : ℝ) * C * D)
      (Eventually.of_forall hG_m) (Eventually.of_forall fun n => Eventually.of_forall (hG_b n))
      (integrable_const _) (Eventually.of_forall hG_l)
  have hFt' : Tendsto (fun n => ∫ p, G n p ∂ν.prod P) atTop (𝓝 0) :=
    hF_t.congr' (Eventually.of_forall fun n =>
      (integral_symmetricGeneratorExtension_of_martingaleProblem hMP (hf n) (hfK n) (hfS n) T).symm)
  have hL_zero : (∫ p, L p ∂ν.prod P) = 0 := tendsto_nhds_unique hG_t hFt'
  have hL_m : AEStronglyMeasurable L (ν.prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop hG_m (Eventually.of_forall hG_l)
  have hL_b (p : ℝ × Path (WFin N)) : ‖L p‖ ≤ Bq := by
    by_cases hp : q (Z p).val = 0
    · simpa only [L, ite_eq_left hp] using hBq (Z p).val
    · simpa only [L, ite_eq_right hp, norm_zero] using (norm_nonneg _).trans (hBq (Z p).val)
  have hL_i : Integrable L (ν.prod P) :=
    (integrable_const _).mono' hL_m (Eventually.of_forall hL_b)
  have hL_nonneg : 0 ≤ᵐ[ν.prod P] L := Eventually.of_forall fun p => by
    change 0 ≤ L p
    by_cases hp : q (Z p).val = 0
    · simp only [L, ite_eq_left hp]
      exact symmetricGeneratorExtension_nonneg_of_zero η hq hqK hqS hqNonneg _ hp
    · simp [L, hp]
  have hL_ae : ∀ᵐ p ∂ν.prod P, L p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hL_nonneg hL_i).mp hL_zero
  refine hL_ae.mono fun p hp hzero => ?_
  change q (Z p).val = 0 at hzero
  simpa only [L, ite_eq_left hzero] using hp

end ISDE.Finite
