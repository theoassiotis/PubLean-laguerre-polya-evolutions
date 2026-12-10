module

public import InverseWishart.LaguerreMehlerHeine
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integral form of the Bessel kernel in arXiv:1901.03117v3, Definition 1.5. -/

@[expose] public section

open scoped Topology
open Filter MeasureTheory Set

namespace InverseWishart

private noncomputable def regularBesselTerm (ν : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (-z)^k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

private theorem regularBessel_tsum (ν z : ℝ) :
    laguerreMehlerHeineLimit ν z = ∑' k : ℕ, regularBesselTerm ν k z := by
  rw [laguerreMehlerHeineLimit_eq_tsum]
  congr 1
  funext k
  unfold regularBesselTerm
  ring

private theorem gamma_lower_shift (ν : ℝ) (hν : -1 < ν) :
    ∃ g : ℝ, 0 < g ∧ ∀ k : ℕ, g ≤ Real.Gamma ((k : ℝ) + ν + 1) := by
  obtain ⟨g, hg, hΓ⟩ := gamma_add_nat_lower (show 0 < ν + 1 by linarith)
  exact ⟨g, hg, fun k => by
    rw [show (k : ℝ) + ν + 1 = ν + 1 + (k : ℝ) by ring]
    exact hΓ k⟩

private theorem norm_regularBesselTerm_le {ν g R z : ℝ} {k : ℕ}
    (hg : 0 < g) (hΓ : g ≤ Real.Gamma ((k : ℝ) + ν + 1)) (hz : |z| ≤ R) :
    ‖regularBesselTerm ν k z‖ ≤ g⁻¹ * (R^k / (k.factorial : ℝ)) := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [regularBesselTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_of_pos (mul_pos hk (hg.trans_le hΓ))]
  calc
    _ ≤ R^k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz _)
        (mul_pos hk (hg.trans_le hΓ)).le
    _ = (Real.Gamma ((k : ℝ) + ν + 1))⁻¹ * (R^k / (k.factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hg hΓ)
      (div_nonneg (pow_nonneg ((abs_nonneg _).trans hz) _) hk.le)

private theorem summable_regularBesselTerm (ν : ℝ) (hν : -1 < ν) (z : ℝ) :
    Summable (fun k : ℕ => regularBesselTerm ν k z) := by
  obtain ⟨g, hg, hΓ⟩ := gamma_lower_shift ν hν
  exact ((Real.summable_pow_div_factorial |z|).mul_left g⁻¹).of_norm_bounded
    (fun k => norm_regularBesselTerm_le hg (hΓ k) le_rfl)

private theorem succ_regularBesselTerm (ν : ℝ) (k : ℕ) (z : ℝ) :
    ((k + 1 : ℕ) : ℝ) * regularBesselTerm ν (k + 1) z =
      -z * regularBesselTerm (ν + 1) k z := by
  simp only [regularBesselTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ]
  rw [show (k : ℝ) + 1 + ν + 1 = (k : ℝ) + (ν + 1) + 1 by ring]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ *
        ((-z) * (-z)^k * (k.factorial : ℝ)⁻¹ *
          (Real.Gamma ((k : ℝ) + (ν + 1) + 1))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hk, one_mul]; ring

private noncomputable def regularBesselDerivTerm (ν : ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => -regularBesselTerm (ν + 1) k z

private theorem hasDerivAt_regularBesselTerm (ν : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (regularBesselTerm ν k) (regularBesselDerivTerm ν z k) z := by
  cases k with
  | zero =>
    have hzero : regularBesselTerm ν 0 = fun _ => (1 : ℝ) / Real.Gamma (ν + 1) := by
      funext t
      simp [regularBesselTerm]
    rw [hzero, regularBesselDerivTerm]
    exact hasDerivAt_const z _
  | succ k =>
    have h := (((hasDerivAt_id z).neg).pow (k + 1)).div_const
      (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1))
    have he : ((k + 1 : ℕ) : ℝ) * (-z)^k * (-1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1)) =
        -regularBesselTerm (ν + 1) k z := by
      simp only [regularBesselTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [show (k : ℝ) + 1 + ν + 1 = (k : ℝ) + (ν + 1) + 1 by ring]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc
        _ = ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ *
            (-((-z)^k * (k.factorial : ℝ)⁻¹ *
              (Real.Gamma ((k : ℝ) + (ν + 1) + 1))⁻¹)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hk, one_mul]; ring
    change HasDerivAt (regularBesselTerm ν (k + 1)) (-regularBesselTerm (ν + 1) k z) z
    rw [← he]
    convert h using 1
    · funext t
      simp only [regularBesselTerm, Pi.pow_apply, Pi.neg_apply, id_eq]
    · simp only [Pi.neg_apply, id_eq, Nat.add_sub_cancel]

private theorem regularBesselDerivTerm_tsum (ν : ℝ) (hν : -1 < ν) (z : ℝ) :
    (∑' k : ℕ, regularBesselDerivTerm ν z k) = -laguerreMehlerHeineLimit (ν + 1) z := by
  have hs := (summable_regularBesselTerm (ν + 1) (by linarith) z).neg
  have hs' : Summable (regularBesselDerivTerm ν z) :=
    (summable_nat_add_iff 1).mp (by simpa [regularBesselDerivTerm, Nat.succ_eq_add_one] using hs)
  rw [hs'.tsum_eq_zero_add, regularBesselDerivTerm, zero_add, regularBessel_tsum, ← tsum_neg]
  rfl

/-- Derivative of the regular Bessel factor, with no restriction on the argument. -/
theorem hasDerivAt_laguerreMehlerHeineLimit (ν : ℝ) (hν : -1 < ν) (z : ℝ) :
    HasDerivAt (laguerreMehlerHeineLimit ν) (-laguerreMehlerHeineLimit (ν + 1) z) z := by
  let R := |z| + 1
  have hz : z ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  obtain ⟨g, hg, hΓ⟩ := gamma_lower_shift (ν + 1) (by linarith)
  let M (k : ℕ) := g⁻¹ * (R^k / (k.factorial : ℝ))
  let M' : ℕ → ℝ := fun k => match k with | 0 => 0 | j + 1 => M j
  have hM : Summable M := (Real.summable_pow_div_factorial R).mul_left g⁻¹
  have hM' : Summable M' := (summable_nat_add_iff 1).mp hM
  have hbound (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      ‖regularBesselDerivTerm ν x k‖ ≤ M' k := by
    cases k with
    | zero => simp [regularBesselDerivTerm, M']
    | succ k =>
      simpa only [regularBesselDerivTerm, M', norm_neg] using
        (norm_regularBesselTerm_le hg (hΓ k) (abs_lt.mpr hx).le)
  have h := hasDerivAt_tsum_of_isPreconnected hM' isOpen_Ioo isPreconnected_Ioo
    (fun k x _ => hasDerivAt_regularBesselTerm ν k x) hbound hz
    (summable_regularBesselTerm ν hν z) hz
  simpa only [← regularBessel_tsum, regularBesselDerivTerm_tsum ν hν] using h

private theorem regularBesselTerm_shift_order (ν : ℝ) (hν : -1 < ν) (k : ℕ) (z : ℝ) :
    regularBesselTerm ν k z = ((k : ℝ) + ν + 1) * regularBesselTerm (ν + 1) k z := by
  have h : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold regularBesselTerm
  rw [show (k : ℝ) + (ν + 1) + 1 = ((k : ℝ) + ν + 1) + 1 by ring,
    Real.Gamma_add_one h.ne']
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [h.ne', (Real.Gamma_pos_of_pos h).ne', hk]

private theorem regularBessel_recurrence (ν : ℝ) (hν : -1 < ν) (z : ℝ) :
    z * laguerreMehlerHeineLimit (ν + 2) z -
      (ν + 1) * laguerreMehlerHeineLimit (ν + 1) z +
      laguerreMehlerHeineLimit ν z = 0 := by
  let g (k : ℕ) := (ν + 1) * regularBesselTerm (ν + 1) k z
  let h : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | j + 1 => -z * regularBesselTerm (ν + 2) j z
  have hg : Summable g := (summable_regularBesselTerm (ν + 1) (by linarith) z).mul_left _
  have hh : Summable h := (summable_nat_add_iff 1).mp
    ((summable_regularBesselTerm (ν + 2) (by linarith) z).mul_left (-z))
  have he (k : ℕ) : regularBesselTerm ν k z = g k + h k := by
    cases k with
    | zero => simpa [g, h] using regularBesselTerm_shift_order ν hν 0 z
    | succ k =>
      rw [regularBesselTerm_shift_order ν hν]
      dsimp only [g, h]
      rw [show ν + 2 = ν + 1 + 1 by ring, ← succ_regularBesselTerm (ν + 1) k z]
      push_cast
      ring
  have hs := (tsum_congr he).trans (hg.tsum_add hh)
  have hg' : (∑' k, g k) = (ν + 1) * laguerreMehlerHeineLimit (ν + 1) z := by
    rw [regularBessel_tsum, ← tsum_mul_left]
  have hh' : (∑' k, h k) = -z * laguerreMehlerHeineLimit (ν + 2) z := by
    rw [hh.tsum_eq_zero_add, regularBessel_tsum, ← tsum_mul_left]
    exact zero_add _
  rw [hg', hh', ← regularBessel_tsum] at hs
  linarith

/-- The Bessel differential equation written for its analytic factor at zero. -/
theorem laguerreMehlerHeineLimit_ode (ν : ℝ) (hν : -1 < ν) (z : ℝ) :
    z * deriv (deriv (laguerreMehlerHeineLimit ν)) z +
      (ν + 1) * deriv (laguerreMehlerHeineLimit ν) z + laguerreMehlerHeineLimit ν z = 0 := by
  have h₁ : deriv (laguerreMehlerHeineLimit ν) = fun z => -laguerreMehlerHeineLimit (ν + 1) z :=
    funext (fun z => (hasDerivAt_laguerreMehlerHeineLimit ν hν z).deriv)
  have h₂ : deriv (fun t => -laguerreMehlerHeineLimit (ν + 1) t) z =
      laguerreMehlerHeineLimit (ν + 2) z := by
    change deriv (-laguerreMehlerHeineLimit (ν + 1)) z = _
    have h := (hasDerivAt_laguerreMehlerHeineLimit (ν + 1) (by linarith) z).neg.deriv
    simpa only [neg_neg, show ν + 1 + 1 = ν + 2 by ring] using h
  rw [h₁, h₂]
  change z * laguerreMehlerHeineLimit (ν + 2) z +
    (ν + 1) * (-laguerreMehlerHeineLimit (ν + 1) z) + laguerreMehlerHeineLimit ν z = 0
  simpa only [mul_neg, sub_eq_add_neg] using regularBessel_recurrence ν hν z

theorem continuous_regularBessel (ν : ℝ) (hν : -1 < ν) :
    Continuous (laguerreMehlerHeineLimit ν) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_laguerreMehlerHeineLimit ν hν z).continuousAt

private theorem intervalIntegrable_regularBessel_pair (ν : ℝ) (hν : -1 < ν) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t^ν * laguerreMehlerHeineLimit ν (t*a) *
      laguerreMehlerHeineLimit ν (t*b)) volume 0 1 := by
  have ha : Continuous (fun t : ℝ => laguerreMehlerHeineLimit ν (t*a)) :=
    (continuous_regularBessel ν hν).comp (continuous_id.mul_const a)
  have hb : Continuous (fun t : ℝ => laguerreMehlerHeineLimit ν (t*b)) :=
    (continuous_regularBessel ν hν).comp (continuous_id.mul_const b)
  have h : IntervalIntegrable (fun t : ℝ => t^ν * laguerreMehlerHeineLimit ν (t*a)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hν).mul_continuousOn ha.continuousOn
  exact h.mul_continuousOn hb.continuousOn

private theorem regularBesselWronskian (ν : ℝ) (hν : -1 < ν) (a b : ℝ) :
    (b-a) * (∫ t in (0:ℝ)..1, t^ν * laguerreMehlerHeineLimit ν (t*a) *
      laguerreMehlerHeineLimit ν (t*b)) =
      (-a * laguerreMehlerHeineLimit (ν+1) a) * laguerreMehlerHeineLimit ν b -
        laguerreMehlerHeineLimit ν a * (-b * laguerreMehlerHeineLimit (ν+1) b) := by
  let F (c t : ℝ) := laguerreMehlerHeineLimit ν (t*c)
  let F₁ (c t : ℝ) := -c * laguerreMehlerHeineLimit (ν+1) (t*c)
  let F₂ (c t : ℝ) := c^2 * laguerreMehlerHeineLimit (ν+2) (t*c)
  let D (t : ℝ) := t^(ν+1) * (F₁ a t * F b t - F a t * F₁ b t)
  have hν₁ : -1 < ν+1 := by linarith
  have hνpos : 0 < ν+1 := by linarith
  have hF (c t : ℝ) : HasDerivAt (F c) (F₁ c t) t := by
    convert (hasDerivAt_laguerreMehlerHeineLimit ν hν (t*c)).comp t
      ((hasDerivAt_id t).mul_const c) using 1
    · rfl
    · dsimp only [F₁]
      ring
  have hF₁ (c t : ℝ) : HasDerivAt (F₁ c) (F₂ c t) t := by
    convert ((hasDerivAt_laguerreMehlerHeineLimit (ν+1) hν₁ (t*c)).comp t
      ((hasDerivAt_id t).mul_const c)).const_mul (-c) using 1
    · rfl
    · dsimp only [F₂]
      rw [show ν + 1 + 1 = ν + 2 by ring]
      ring
  have hode (c t : ℝ) : t * F₂ c t + (ν+1) * F₁ c t + c * F c t = 0 := by
    dsimp only [F₂, F₁, F]
    linear_combination c * regularBessel_recurrence ν hν (t*c)
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt D ((b-a) * (t^ν * F a t * F b t)) t := by
    have hP : HasDerivAt (fun s : ℝ => s^(ν+1)) ((ν+1) * t^ν) t := by
      simpa only [add_sub_cancel_right] using
        (Real.hasDerivAt_rpow_const (p := ν+1) (Or.inl ht.ne'))
    have hd := hP.mul (((hF₁ a t).mul (hF b t)).sub ((hF a t).mul (hF₁ b t)))
    convert hd using 1
    rw [Real.rpow_add ht, Real.rpow_one]
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination t^ν * (F a t * hode b t - F b t * hode a t)
  have hFc (c : ℝ) : Continuous (F c) :=
    continuous_iff_continuousAt.mpr fun z => (hF c z).continuousAt
  have hF₁c (c : ℝ) : Continuous (F₁ c) :=
    continuous_iff_continuousAt.mpr fun z => (hF₁ c z).continuousAt
  have hD : Continuous D :=
    (Real.continuous_rpow_const hνpos.le).mul
      (((hF₁c a).mul (hFc b)).sub ((hFc a).mul (hF₁c b)))
  have hint : IntervalIntegrable (fun t => (b-a) * (t^ν * F a t * F b t)) volume 0 1 :=
    (intervalIntegrable_regularBessel_pair ν hν a b).const_mul (b-a)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hD.continuousOn
    (fun t ht => hderiv t ht.1) hint
  rw [intervalIntegral.integral_const_mul] at h
  simpa only [D, F, F₁, Real.zero_rpow hνpos.ne', zero_mul, Real.one_rpow, one_mul, sub_zero] using h

private theorem two_sqrt_div_four {s : ℝ} (hs : 0 ≤ s) : 2 * Real.sqrt (s/4) = Real.sqrt s := by
  have h : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hs, h]
  ring

private theorem besselJ_eq_regular_factor (ν : ℝ) {s : ℝ} (hs : 0 < s) :
    besselJ ν (Real.sqrt s) = (s/4)^(ν/2) * laguerreMehlerHeineLimit ν (s/4) := by
  rw [laguerreMehlerHeineLimit_eq_bessel ν (by positivity : 0 < s/4), two_sqrt_div_four hs.le]

private theorem besselJ_succ_mul_sqrt_eq (ν : ℝ) {s : ℝ} (hs : 0 < s) :
    Real.sqrt s * besselJ (ν+1) (Real.sqrt s) =
      2 * (s/4) * (s/4)^(ν/2) * laguerreMehlerHeineLimit (ν+1) (s/4) := by
  have hpos : 0 < s/4 := by positivity
  rw [besselJ_eq_regular_factor (ν+1) hs, show (ν+1)/2 = ν/2+1/2 by ring,
    Real.rpow_add hpos, ← Real.sqrt_eq_rpow, ← two_sqrt_div_four hs.le]
  calc
    _ = 2 * (Real.sqrt (s/4))^2 * (s/4)^(ν/2) * laguerreMehlerHeineLimit (ν+1) (s/4) := by ring
    _ = _ := by rw [Real.sq_sqrt hpos.le]

private theorem besselJ_pair_eq_regular (ν : ℝ) (x y : Positive) {t : ℝ} (ht : 0 < t) :
    besselJ ν (Real.sqrt (t*x.val)) * besselJ ν (Real.sqrt (t*y.val)) =
      ((x.val/4)^(ν/2)*(y.val/4)^(ν/2)) *
        (t^ν * laguerreMehlerHeineLimit ν (t*(x.val/4)) * laguerreMehlerHeineLimit ν (t*(y.val/4))) := by
  rw [besselJ_eq_regular_factor ν (mul_pos ht x.property),
    besselJ_eq_regular_factor ν (mul_pos ht y.property)]
  simp only [mul_div_assoc]
  rw [Real.mul_rpow ht.le (div_nonneg x.property.le (by norm_num) : 0 ≤ x.val/4),
    Real.mul_rpow ht.le (div_nonneg y.property.le (by norm_num) : 0 ≤ y.val/4),
    show t^ν = t^(ν/2) * t^(ν/2) by rw [← Real.rpow_add ht]; congr 1; ring]
  ring

private theorem integral_besselJ_pair_eq_regular (ν : ℝ) (x y : Positive) :
    (∫ t in (0:ℝ)..1, besselJ ν (Real.sqrt (t*x.val)) * besselJ ν (Real.sqrt (t*y.val))) =
      ((x.val/4)^(ν/2)*(y.val/4)^(ν/2)) *
        ∫ t in (0:ℝ)..1, t^ν * laguerreMehlerHeineLimit ν (t*(x.val/4)) *
          laguerreMehlerHeineLimit ν (t*(y.val/4)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact besselJ_pair_eq_regular ν x y ht.1

/-- Bessel kernel in the form used for a weighted Riemann sum at the Laguerre hard edge. -/
theorem besselKernel_eq_integral_mehlerHeine (ν : ℝ) (hν : -1 < ν) (x y : Positive) :
    besselKernel ν x y = ((x.val/4)^(ν/2)*(y.val/4)^(ν/2))/4 *
      ∫ t in (0:ℝ)..1, t^ν * laguerreMehlerHeineLimit ν (t*(x.val/4)) *
        laguerreMehlerHeineLimit ν (t*(y.val/4)) := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [besselKernel, ite_eq_left (rfl : x = x)]
    simp only [pow_two (besselJ ν _), integral_besselJ_pair_eq_regular]
    ring
  · have hne : x.val - y.val ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    rw [besselKernel, ite_eq_right hxy, besselJ_succ_mul_sqrt_eq ν x.property,
      besselJ_succ_mul_sqrt_eq ν y.property, besselJ_eq_regular_factor ν y.property,
      besselJ_eq_regular_factor ν x.property]
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne)).mpr
    linear_combination 2 * ((x.val/4)^(ν/2)*(y.val/4)^(ν/2)) *
      regularBesselWronskian ν hν (x.val/4) (y.val/4)

/-- In the range of the paper, the Bessel product is integrable and gives the stated kernel. -/
theorem besselKernelIntegralRepresentation : Draft.BesselKernelIntegralRepresentation := by
  intro ν hν x y
  constructor
  · apply ((intervalIntegrable_regularBessel_pair ν hν (x.val/4) (y.val/4)).const_mul
      ((x.val/4)^(ν/2)*(y.val/4)^(ν/2))).congr
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact (besselJ_pair_eq_regular ν x y ht.1).symm
  · rw [integral_besselJ_pair_eq_regular, besselKernel_eq_integral_mehlerHeine ν hν x y]
    ring

end InverseWishart
