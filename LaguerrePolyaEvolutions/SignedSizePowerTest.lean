module

public import LaguerrePolyaEvolutions.BoundedItoSquare
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth power test for the signed-size estimates in Lemma 2.4 (28) of
arXiv:2611.08073v1. Its derivatives agree with the ordinary real powers on
the full nonnegative range of the signed size. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

private def sizePowerBase (x : ℝ) : ℝ := 1 + Real.smoothTransition (2 * x + 2) * x

private theorem sizePowerBase_pos (x : ℝ) : 0 < sizePowerBase x := by
  unfold sizePowerBase
  by_cases h : x ≤ -1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    exact zero_lt_one
  · by_cases hx : 0 ≤ x
    · exact add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (Real.smoothTransition.nonneg _) hx)
    · have hl : 1 * x ≤ Real.smoothTransition (2 * x + 2) * x :=
        mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one _) (le_of_not_ge hx)
      linarith

private theorem sizePowerBase_eq {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    sizePowerBase x = 1 + x := by
  rw [sizePowerBase, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem contDiff_sizePowerBase {k : ℕ∞} : ContDiff ℝ k sizePowerBase := by
  unfold sizePowerBase
  have h : ContDiff ℝ k (fun x : ℝ => 2 * x + 2) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp h).mul contDiff_id)

private def scalarPower (p x : ℝ) : ℝ := sizePowerBase x ^ p

/-- A globally smooth extension of `(1 + R)^p` in the sole size coordinate. -/
@[no_expose] def signedSizePowerTest (p : ℝ) (x : Unit → ℝ) : ℝ := scalarPower p (x ())

theorem signedSizePowerTest_eq (p : ℝ) {x : Unit → ℝ} (hx : 0 ≤ x ()) :
    signedSizePowerTest p x = (1 + x ()) ^ p := by
  simp only [signedSizePowerTest, scalarPower, sizePowerBase_eq (by linarith : -(1 / 2 : ℝ) ≤ x ())]

theorem contDiff_signedSizePowerTest {k : ℕ∞} (p : ℝ) :
    ContDiff ℝ k (signedSizePowerTest p) :=
  (contDiff_sizePowerBase.rpow_const_of_ne (p := p) (fun x => (sizePowerBase_pos x).ne')).comp
    (contDiff_apply ℝ (fun _ : Unit => ℝ) ())

private theorem hasDerivAt_shiftedPower (p : ℝ) {x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  simpa only [one_mul] using h.rpow_const (p := p) (Or.inl (by linarith : 1 + x ≠ 0))

private theorem hasDerivAt_scalarPower (p : ℝ) {x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    HasDerivAt (scalarPower p) (p * (1 + x) ^ (p - 1)) x := by
  apply (hasDerivAt_shiftedPower p hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact congrArg (fun t : ℝ => t ^ p) (sizePowerBase_eq hy.le)

private def sizeCoordinate : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

private theorem hasFDerivAt_signedSizePowerTest_of_lt (p : ℝ) {x : Unit → ℝ}
    (hx : -(1 / 2 : ℝ) < x ()) :
    HasFDerivAt (signedSizePowerTest p) ((p * (1 + x ()) ^ (p - 1)) • sizeCoordinate) x :=
  (hasDerivAt_scalarPower p hx).comp_hasFDerivAt x sizeCoordinate.hasFDerivAt

private theorem hasFDerivAt_gradient_signedSizePowerTest (p : ℝ) {x : Unit → ℝ}
    (hx : 0 ≤ x ()) :
    HasFDerivAt (fderiv ℝ (signedSizePowerTest p))
      (((p * (p - 1) * (1 + x ()) ^ (p - 2)) • sizeCoordinate).smulRight sizeCoordinate) x := by
  have hx' : -(1 / 2 : ℝ) < x () := by linarith
  have hd : HasDerivAt (fun y : ℝ => p * (1 + y) ^ (p - 1))
      (p * (p - 1) * (1 + x ()) ^ (p - 2)) (x ()) := by
    simpa only [show p - 1 - 1 = p - 2 by ring, mul_assoc] using
      (hasDerivAt_shiftedPower (p - 1) hx').const_mul p
  apply ((hd.comp_hasFDerivAt x sizeCoordinate.hasFDerivAt).smul_const sizeCoordinate).congr_of_eventuallyEq
  have hnear : ∀ᶠ y : Unit → ℝ in 𝓝 x, -(1 / 2 : ℝ) < y () :=
    continuousAt_const.eventually_lt (continuous_apply ()).continuousAt hx'
  filter_upwards [hnear] with y hy
  exact (hasFDerivAt_signedSizePowerTest_of_lt p hy).fderiv

/-- The first unit-coordinate jet at a nonnegative size. -/
theorem itoFirstOrder_signedSizePowerTest (p : ℝ) {x : Unit → ℝ} (hx : 0 ≤ x ()) :
    itoFirstOrder (signedSizePowerTest p) x () = p * (1 + x ()) ^ (p - 1) := by
  rw [itoFirstOrder, (hasFDerivAt_signedSizePowerTest_of_lt p (by linarith)).fderiv]
  simp [sizeCoordinate]

/-- The second unit-coordinate jet at a nonnegative size. -/
theorem itoSecondOrder_signedSizePowerTest (p : ℝ) {x : Unit → ℝ} (hx : 0 ≤ x ()) :
    itoSecondOrder (signedSizePowerTest p) x () () = p * (p - 1) * (1 + x ()) ^ (p - 2) := by
  rw [itoSecondOrder, (hasFDerivAt_gradient_signedSizePowerTest p hx).fderiv]
  simp [sizeCoordinate]

/-- The drift of the power coordinate at the nonnegative size `R`. -/
def signedSizePowerDrift (p R b q : ℝ) : ℝ :=
  (p * (1 + R) ^ (p - 1)) * b + (1 / 2 : ℝ) * (p * (p - 1) * (1 + R) ^ (p - 2)) * q

/-- Its quadratic-variation density in terms of the original density `q`. -/
def signedSizePowerVariance (p R q : ℝ) : ℝ := (p * (1 + R) ^ (p - 1)) ^ 2 * q

/-- The scalar Itô generator gives the exact power drift. -/
theorem itoGenerator_signedSizePowerTest (p : ℝ) {x : Unit → ℝ} (hx : 0 ≤ x ())
    (a : Unit → ℝ) (q : Unit → Unit → ℝ) :
    itoGenerator (signedSizePowerTest p) x a q = signedSizePowerDrift p (x ()) (a ()) (q () ()) := by
  simp only [itoGenerator, Fintype.sum_unique, PUnit.default_eq_unit,
    itoFirstOrder_signedSizePowerTest p hx, itoSecondOrder_signedSizePowerTest p hx, signedSizePowerDrift]
  ring

/-- The ordered real gradient-square contraction gives the power variance. -/
theorem signedSizePowerTest_gradient_square_eq (p : ℝ) {x : Unit → ℝ} (hx : 0 ≤ x ())
    (q : Unit → Unit → ℝ) :
    (∑ i : Unit, ∑ j : Unit,
      itoFirstOrder (signedSizePowerTest p) x i * itoFirstOrder (signedSizePowerTest p) x j * q i j) =
    signedSizePowerVariance p (x ()) (q () ()) := by
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, itoFirstOrder_signedSizePowerTest p hx,
    signedSizePowerVariance, pow_two]

theorem itoSquareDensity_signedSizePowerTest {Ω : Type} (p : ℝ) (X : Process Ω (Unit → ℝ))
    (q : Unit → Unit → Process Ω ℝ) (t : Time) (ω : Ω) (hx : 0 ≤ X t ω ()) :
    itoSquareDensity (signedSizePowerTest p) X q t ω =
      signedSizePowerVariance p (X t ω ()) (q () () t ω) :=
  signedSizePowerTest_gradient_square_eq p hx (fun i j => q i j t ω)

theorem one_le_signedSizePowerTest {p : ℝ} (hp : 0 ≤ p) {x : Unit → ℝ} (hx : 0 ≤ x ()) :
    1 ≤ signedSizePowerTest p x := by
  rw [signedSizePowerTest_eq p hx]
  exact Real.one_le_rpow (by linarith) hp

theorem signedSizePowerTest_sq_eq (p : ℝ) {x : Unit → ℝ} (hx : 0 ≤ x ()) :
    (signedSizePowerTest p x) ^ 2 = (1 + x ()) ^ (2 * p) := by
  rw [signedSizePowerTest_eq p hx, mul_comm (2 : ℝ) p, Real.rpow_mul (by positivity), Real.rpow_two]

private theorem rpow_pred_mul {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ (p - 1) * x = x ^ p := by
  rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']

private theorem rpow_pred_two_mul_sq {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ (p - 2) * x ^ 2 = x ^ p := by
  rw [Real.rpow_sub hx, Real.rpow_two, div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')]

/-- The size drift and covariance bounds imply the linear-in-power drift bound. -/
theorem abs_signedSizePowerDrift_le {p R b q A : ℝ} (hR : 0 ≤ R) (hp : (1 / 2 : ℝ) ≤ p)
    (hb : |b| ≤ A * (1 + R)) (hq : 0 ≤ q) (hqR : q ≤ 16 * R ^ 2) :
    |signedSizePowerDrift p R b q| ≤ (p * A + 8 * |p * (p - 1)|) * (1 + R) ^ p := by
  let x := 1 + R
  have hx : 0 < x := by dsimp [x]; linarith
  have hp₀ : 0 ≤ p := by linarith
  have hq' : q ≤ 16 * x ^ 2 := hqR.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR (by dsimp [x]; linarith) 2) (by norm_num))
  have h₁ : 0 ≤ p * x ^ (p - 1) := mul_nonneg hp₀ (Real.rpow_nonneg hx.le _)
  have h₂ : 0 ≤ (1 / 2 : ℝ) * |p * (p - 1)| * x ^ (p - 2) := by positivity
  calc
    |signedSizePowerDrift p R b q| ≤ |p * x ^ (p - 1) * b| +
        |(1 / 2 : ℝ) * (p * (p - 1) * x ^ (p - 2)) * q| := abs_add_le _ _
    _ = p * x ^ (p - 1) * |b| + (1 / 2 : ℝ) * |p * (p - 1)| * x ^ (p - 2) * q := by
      rw [abs_mul (p * x ^ (p - 1)) b, abs_of_nonneg h₁]
      rw [abs_mul _ q, abs_of_nonneg hq, abs_mul (1 / 2 : ℝ),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_mul (p * (p - 1)), abs_of_nonneg (Real.rpow_nonneg hx.le (p - 2))]
      ring
    _ ≤ p * x ^ (p - 1) * (A * x) + (1 / 2 : ℝ) * |p * (p - 1)| * x ^ (p - 2) * (16 * x ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hb h₁) (mul_le_mul_of_nonneg_left hq' h₂)
    _ = p * A * (x ^ (p - 1) * x) + 8 * |p * (p - 1)| * (x ^ (p - 2) * x ^ 2) := by ring
    _ = _ := by rw [rpow_pred_mul hx p, rpow_pred_two_mul_sq hx p]; dsimp [x]; ring

theorem signedSizePowerVariance_nonneg (p R : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ signedSizePowerVariance p R q := mul_nonneg (sq_nonneg _) hq

/-- The power variance satisfies the quadratic-in-power bound. -/
theorem signedSizePowerVariance_le {p R q : ℝ} (hR : 0 ≤ R) (hq : q ≤ 16 * R ^ 2) :
    signedSizePowerVariance p R q ≤ 16 * p ^ 2 * ((1 + R) ^ p) ^ 2 := by
  let x := 1 + R
  have hx : 0 < x := by dsimp [x]; linarith
  have hq' : q ≤ 16 * x ^ 2 := hq.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR (by dsimp [x]; linarith) 2) (by norm_num))
  calc
    signedSizePowerVariance p R q ≤ (p * x ^ (p - 1)) ^ 2 * (16 * x ^ 2) :=
      mul_le_mul_of_nonneg_left hq' (sq_nonneg _)
    _ = 16 * p ^ 2 * (x ^ (p - 1) * x) ^ 2 := by ring
    _ = _ := by rw [rpow_pred_mul hx p]

end LaguerrePolyaEvolutions
