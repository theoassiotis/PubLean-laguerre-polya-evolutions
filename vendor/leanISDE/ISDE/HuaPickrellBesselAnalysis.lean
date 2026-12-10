import CauchyMoments.BesselLimitDensity
import CauchyMoments.BesselRecurrence
import ISDE.HuaPickrellEquilibriumDefinition
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Shift




open Filter Set
open scoped ContDiff Topology

namespace ISDE

open CauchyMoments

/-- The adjacent-order Bessel recurrence on the full positive-Gamma range. -/
theorem besselJ_recurrence_real_full (a x : ℝ) (ha : -1 < a) (hx : 0 < x) :
    realBesselJ a x = 2 * (a + 1) / x * realBesselJ (a + 1) x - realBesselJ (a + 2) x := by
  apply Complex.ofReal_injective
  push_cast
  rw [realBesselJ_coe _ _ hx, realBesselJ_coe _ _ hx, realBesselJ_coe _ _ hx]
  push_cast
  exact besselJ_recurrence (a : ℂ) (x : ℂ) (by norm_num; linarith)
    (Complex.ofReal_ne_zero.mpr hx.ne')

theorem isOpen_huaPickrellPointSpace : IsOpen huaPickrellPointSpace :=
  isOpen_ne

private theorem continuousOn_realBesselJ_pos (a : ℝ) :
    ContinuousOn (realBesselJ a) (Ioi 0) :=
  fun x hx => (hasDerivAt_realBesselJ a x hx).continuousAt.continuousWithinAt

private theorem contDiffOn_realBesselJ_pos (a : ℝ) :
    ContDiffOn ℝ 1 (realBesselJ a) (Ioi 0) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (hasDerivAt_realBesselJ a x hx).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  have h : ContinuousOn (fun x => a / x * realBesselJ a x - realBesselJ (a + 1) x) (Ioi 0) :=
    ((continuousOn_const.div continuousOn_id (fun _ hx => (ne_of_gt hx))).mul
    (continuousOn_realBesselJ_pos a)).sub (continuousOn_realBesselJ_pos (a + 1))
  exact h.congr (fun x hx => (hasDerivAt_realBesselJ a x hx).deriv)

theorem contDiffAt_sign_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 Real.sign z := by
  rcases lt_or_gt_of_ne hz with h | h
  · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    exact Real.sign_of_neg hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with x hx
    exact Real.sign_of_pos hx

private theorem inv_sqrt_eq_rpow_neg_half (x : ℝ) (hx : 0 ≤ x) :
    1 / Real.sqrt x = x ^ (-(1 / 2 : ℝ)) := by
  rw [one_div, Real.sqrt_eq_rpow, Real.rpow_neg hx]

private theorem contDiffAt_besselWeight (a : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun x => (1 / Real.sqrt |x|) * realBesselJ a (1 / |x|)) z := by
  have hzabs : |z| ≠ 0 := abs_ne_zero.mpr hz
  have hInv : ContDiffAt ℝ 1 (fun x : ℝ => 1 / |x|) z :=
    ContDiffAt.div contDiffAt_const (contDiffAt_abs hz) hzabs
  have hB : ContDiffAt ℝ 1 (realBesselJ a) (1 / |z|) :=
    (contDiffOn_realBesselJ_pos a).contDiffAt
      (isOpen_Ioi.mem_nhds (one_div_pos.mpr (abs_pos.mpr hz)))
  have hWeight : ContDiffAt ℝ 1 (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) |z| :=
    contDiffAt_id.rpow_const_of_ne hzabs
  simp_rw [inv_sqrt_eq_rpow_neg_half _ (abs_nonneg _)]
  have hComposed : ContDiffAt ℝ 1 (realBesselJ a ∘ fun x : ℝ => 1 / |x|) z :=
    hB.comp z hInv
  exact (hWeight.comp z (contDiffAt_abs hz)).mul hComposed

/-- The first normalized factor is C¹ on the punctured line. -/
theorem contDiffAt_huaPickrellBesselY1 (s : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (huaPickrellBesselY1 s) z :=
  contDiffAt_const.mul (contDiffAt_besselWeight (s - 1 / 2) hz)

/-- The signed second factor is C¹ on both half-lines. -/
theorem contDiffAt_huaPickrellBesselY2 (s : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (huaPickrellBesselY2 s) z := by
  let c := (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)
  have h : ContDiffAt ℝ 1
      (fun x => c * (Real.sign x * ((1 / Real.sqrt |x|) *
        realBesselJ (s + 1 / 2) (1 / |x|)))) z :=
    contDiffAt_const.mul ((contDiffAt_sign_of_ne_zero hz).mul
      (contDiffAt_besselWeight (s + 1 / 2) hz))
  convert h using 1
  funext x
  unfold huaPickrellBesselY2
  dsimp only [c]
  ring

theorem contDiffOn_huaPickrellBesselY1 (s : ℝ) :
    ContDiffOn ℝ 1 (huaPickrellBesselY1 s) huaPickrellPointSpace :=
  fun _ hx => (contDiffAt_huaPickrellBesselY1 s hx).contDiffWithinAt

theorem contDiffOn_huaPickrellBesselY2 (s : ℝ) :
    ContDiffOn ℝ 1 (huaPickrellBesselY2 s) huaPickrellPointSpace :=
  fun _ hx => (contDiffAt_huaPickrellBesselY2 s hx).contDiffWithinAt

theorem huaPickrellBesselKernel_diagonal (s x : ℝ) :
    huaPickrellBesselKernel s x x = huaPickrellBesselCoefficient s *
      (deriv (huaPickrellBesselY1 s) x * huaPickrellBesselY2 s x -
        huaPickrellBesselY1 s x * deriv (huaPickrellBesselY2 s) x) := by
  change huaPickrellBesselCoefficient s * (if x = x then _ else _) = _
  rw [ite_eq_left rfl]

theorem huaPickrellBesselKernel_of_ne (s z w : ℝ) (h : z ≠ w) :
    huaPickrellBesselKernel s z w = huaPickrellBesselCoefficient s *
      ((huaPickrellBesselY1 s z * huaPickrellBesselY2 s w -
        huaPickrellBesselY1 s w * huaPickrellBesselY2 s z) / (z - w)) := by
  change huaPickrellBesselCoefficient s * (if z = w then _ else _) = _
  rw [ite_eq_right h]

@[simp] theorem huaPickrellBesselY1_neg (s z : ℝ) :
    huaPickrellBesselY1 s (-z) = huaPickrellBesselY1 s z := by
  simp only [huaPickrellBesselY1, abs_neg]

@[simp] theorem huaPickrellBesselY2_neg (s z : ℝ) :
    huaPickrellBesselY2 s (-z) = -huaPickrellBesselY2 s z := by
  simp only [huaPickrellBesselY2, abs_neg, Real.sign_neg, neg_div, neg_mul, mul_neg]

theorem huaPickrellBesselKernel_neg_neg (s z w : ℝ) :
    huaPickrellBesselKernel s (-z) (-w) = huaPickrellBesselKernel s z w := by
  rcases eq_or_ne z w with rfl | h
  · have h1 := deriv_comp_neg (f := huaPickrellBesselY1 s) (x := z)
    have h2 := deriv_comp_neg (f := huaPickrellBesselY2 s) (x := z)
    rw [show (fun x => huaPickrellBesselY1 s (-x)) = huaPickrellBesselY1 s from
      funext (huaPickrellBesselY1_neg s)] at h1
    rw [show (fun x => huaPickrellBesselY2 s (-x)) = fun x => -huaPickrellBesselY2 s x from
      funext (huaPickrellBesselY2_neg s)] at h2
    change deriv (-huaPickrellBesselY2 s) z = _ at h2
    rw [deriv.neg] at h2
    simp only [huaPickrellBesselKernel_diagonal, huaPickrellBesselY1_neg, huaPickrellBesselY2_neg]
    rw [show deriv (huaPickrellBesselY1 s) (-z) = -deriv (huaPickrellBesselY1 s) z by linarith,
      show deriv (huaPickrellBesselY2 s) (-z) = deriv (huaPickrellBesselY2 s) z by linarith]
    ring
  · have hn : -z ≠ -w := fun e => h (by linarith)
    rw [huaPickrellBesselKernel_of_ne _ _ _ hn, huaPickrellBesselKernel_of_ne _ _ _ h]
    simp only [huaPickrellBesselY1_neg, huaPickrellBesselY2_neg, mul_neg]
    rw [show -z - -w = -(z - w) by ring, show
      -(huaPickrellBesselY1 s z * huaPickrellBesselY2 s w) -
        -(huaPickrellBesselY1 s w * huaPickrellBesselY2 s z) =
      -(huaPickrellBesselY1 s z * huaPickrellBesselY2 s w -
        huaPickrellBesselY1 s w * huaPickrellBesselY2 s z) by ring, neg_div_neg_eq]

theorem huaPickrellBesselY1_eq_besselLimitP (s x : ℝ) (hx : 0 < x) :
    huaPickrellBesselY1 s x = besselLimitP s x := by
  rw [huaPickrellBesselY1, besselLimitP, abs_of_pos hx, inv_sqrt_eq_rpow_neg_half x hx.le]
  simp only [one_div, mul_assoc]

theorem huaPickrellBesselY2_eq_besselLimitQ (s x : ℝ) (hx : 0 < x) :
    huaPickrellBesselY2 s x = besselLimitQ s x := by
  rw [huaPickrellBesselY2, besselLimitQ, Real.sign_of_pos hx, abs_of_pos hx,
    inv_sqrt_eq_rpow_neg_half x hx.le]
  simp only [one_div, mul_assoc]

/-- The diagonal in the signed convention restricts to the existing
positive-half-line density. The identity of expressions holds for all
parameters, including the range of the Cauchy moments convergence theorem. -/
theorem huaPickrellBesselKernel_diagonal_eq_limitingCauchyBesselDensity
    (s x : ℝ) (hx : 0 < x) :
    huaPickrellBesselKernel s x x = limitingCauchyBesselDensity s x := by
  have hP : huaPickrellBesselY1 s =ᶠ[𝓝 x] besselLimitP s := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact huaPickrellBesselY1_eq_besselLimitP s y hy
  have hQ : huaPickrellBesselY2 s =ᶠ[𝓝 x] besselLimitQ s := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact huaPickrellBesselY2_eq_besselLimitQ s y hy
  rw [huaPickrellBesselKernel_diagonal, hP.deriv_eq, hQ.deriv_eq,
    hP.eq_of_nhds, hQ.eq_of_nhds, huaPickrellBesselCoefficient, limitingCauchyBesselDensity]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
  ring

theorem continuousAt_deriv_of_contDiffAt_one {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  change ContinuousAt (fun y => fderiv ℝ f y 1) x
  exact (continuous_eval_const (1 : ℝ)).continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)

private theorem continuousAt_joint_dslope_diagonal {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (fun p : ℝ × ℝ => dslope f p.2 p.1) (x, x) := by
  have h := (hf.hasStrictDerivAt one_ne_zero).hasStrictFDerivAt.isLittleO.tendsto_div_nhds_zero
  have he : Tendsto
      (fun p : ℝ × ℝ => (f p.1 - f p.2 - (p.1 - p.2) * deriv f x) / (p.1 - p.2))
      (𝓝 (x, x)) (𝓝 0) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h
  have hFst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (x, x) := continuous_fst.continuousAt
  have hDeriv : Tendsto (fun p : ℝ × ℝ => deriv f p.1) (𝓝 (x, x)) (𝓝 (deriv f x)) :=
    (continuousAt_deriv_of_contDiffAt_one hf).tendsto.comp hFst.tendsto
  have hBranch :
      Tendsto (fun p : ℝ × ℝ => deriv f x +
        (f p.1 - f p.2 - (p.1 - p.2) * deriv f x) / (p.1 - p.2))
        (𝓝 (x, x)) (𝓝 (deriv f x)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := deriv f x)).add he
  simpa only [ContinuousAt, dslope_same] using
    ((hDeriv.if' (p := fun p => p.1 = p.2) hBranch).congr fun p => by
      by_cases hp : p.1 = p.2
      · rw [ite_eq_left hp, hp, dslope_same]
      · rw [ite_eq_right hp, dslope_of_ne _ hp, slope_def_field]
        field_simp [sub_ne_zero.mpr hp]
        ring)

theorem continuousAt_joint_dslope {f : ℝ → ℝ} {z w : ℝ}
    (hz : ContDiffAt ℝ 1 f z) (hw : ContDiffAt ℝ 1 f w) :
    ContinuousAt (fun p : ℝ × ℝ => dslope f p.2 p.1) (z, w) := by
  rcases eq_or_ne z w with rfl | h
  · exact continuousAt_joint_dslope_diagonal hz
  · have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (z, w), p.1 ≠ p.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h
    have hc : ContinuousAt (fun p : ℝ × ℝ => (f p.1 - f p.2) / (p.1 - p.2)) (z, w) :=
      ((hz.continuousAt.comp continuous_fst.continuousAt).sub
        (hw.continuousAt.comp continuous_snd.continuousAt)).div
        ((continuous_fst.sub continuous_snd).continuousAt) (sub_ne_zero.mpr h)
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with p hp
    rw [dslope_of_ne _ hp, slope_def_field]

theorem huaPickrellBesselKernel_eq_dslope (s z w : ℝ) :
    huaPickrellBesselKernel s z w = huaPickrellBesselCoefficient s *
      (huaPickrellBesselY2 s w * dslope (huaPickrellBesselY1 s) w z -
        huaPickrellBesselY1 s w * dslope (huaPickrellBesselY2 s) w z) := by
  rcases eq_or_ne z w with rfl | h
  · rw [huaPickrellBesselKernel_diagonal, dslope_same, dslope_same]
    ring
  · rw [huaPickrellBesselKernel_of_ne _ _ _ h, dslope_of_ne _ h, dslope_of_ne _ h,
      slope_def_field, slope_def_field]
    ring

/-- The value on the diagonal removes the singularity jointly in the two
variables, everywhere away from the excluded point. -/
theorem continuousAt_huaPickrellBesselKernel (s : ℝ) {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => huaPickrellBesselKernel s p.1 p.2) (z, w) := by
  simp_rw [huaPickrellBesselKernel_eq_dslope]
  have hsnd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (z, w) := continuous_snd.continuousAt
  have hY1 := (contDiffAt_huaPickrellBesselY1 s hw).continuousAt.comp hsnd
  have hY2 := (contDiffAt_huaPickrellBesselY2 s hw).continuousAt.comp hsnd
  have hDiv1 := continuousAt_joint_dslope (contDiffAt_huaPickrellBesselY1 s hz)
    (contDiffAt_huaPickrellBesselY1 s hw)
  have hDiv2 := continuousAt_joint_dslope (contDiffAt_huaPickrellBesselY2 s hz)
    (contDiffAt_huaPickrellBesselY2 s hw)
  exact continuousAt_const.mul ((hY2.mul hDiv1).sub (hY1.mul hDiv2))

theorem continuousOn_huaPickrellBesselKernel (s : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => huaPickrellBesselKernel s p.1 p.2)
      (huaPickrellPointSpace ×ˢ huaPickrellPointSpace) :=
  fun _ hp => (continuousAt_huaPickrellBesselKernel s hp.1 hp.2).continuousWithinAt

end ISDE
