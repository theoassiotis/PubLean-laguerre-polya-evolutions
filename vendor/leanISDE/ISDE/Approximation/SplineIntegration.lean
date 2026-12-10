import ISDE.Approximation.SplineRecurrence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.LinearAlgebra.Lagrange

/-! Integration by parts for the finite spline pieces in (60). For the
smallest gap between the two levels the last differentiated spline can
be a step function. The weak derivative computation includes that case. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace ISDE.Approximation

private theorem integral_truncatedPower_mul (a : ℝ) (q : ℕ) (f : ℝ → ℝ) :
    (∫ x, truncatedPower a q x * f x) = ∫ x in Iic a, (a - x)^q * f x := by
  have h : (fun x => truncatedPower a q x * f x) =
      (Iio a).indicator (fun x => (a - x)^q * f x) := by
    funext x
    by_cases hx : x < a <;> simp [truncatedPower, hx, indicator_apply]
  rw [h, integral_indicator measurableSet_Iio, integral_Iic_eq_integral_Iio]

/-- One integration by parts of a positive power of the truncated linear
factor. The boundary term vanishes at the knot, even when the resulting
power is the indicator function. -/
theorem integral_truncatedPower_mul_deriv (a : ℝ) (q : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ x, truncatedPower a (q+1) x * deriv f x) =
      (q+1 : ℝ) * ∫ x, truncatedPower a q x * f x := by
  let p (k : ℕ) (x : ℝ) := (a - x)^k
  let d (x : ℝ) := -(q+1 : ℝ) * p q x
  have hp (k : ℕ) : Continuous (p k) := (continuous_const.sub continuous_id).pow k
  have hd : Continuous d := continuous_const.mul (hp q)
  have hP (x : ℝ) : HasDerivAt (p (q+1)) (d x) x := by
    have h := ((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow (q+1)
    change HasDerivAt (p (q+1)) ((q+1 : ℕ) * (a-x)^(q+1-1) * (0-1)) x at h
    convert h using 1
    simp [d, p, Nat.cast_add]
    ring
  have hF (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hpf' : IntegrableOn (p (q+1) * deriv f) (Iic a) :=
    ((hp (q+1)).mul hf.continuous_deriv_one).integrable_of_hasCompactSupport
      hs.deriv.mul_left |>.integrableOn
  have hdF : IntegrableOn (d * f) (Iic a) :=
    (hd.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left |>.integrableOn
  have ha : Tendsto (p (q+1) * f) (𝓝[<] a) (𝓝 0) := by
    have hv : (p (q+1) * f) a = 0 := by simp [p, Pi.mul_apply]
    rw [← hv]
    exact ((hp (q+1)).mul hf.continuous).continuousAt.continuousWithinAt
  have hbot : Tendsto (p (q+1) * f) atBot (𝓝 0) := by
    obtain ⟨m, hm⟩ := hs.bddBelow
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot m] with x hx
    have hxt : x ∉ tsupport f := fun h => hx.not_ge (hm h)
    simp [image_eq_zero_of_notMem_tsupport hxt]
  have h := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul
    (fun x _ => hP x) (fun x _ => hF x) hpf' hdF ha hbot
  rw [integral_truncatedPower_mul, integral_truncatedPower_mul]
  change (∫ x in Iic a, p (q+1) x * deriv f x) =
    (q+1 : ℝ) * ∫ x in Iic a, p q x * f x
  rw [h, sub_self, zero_sub]
  simp only [d, neg_mul, mul_assoc, integral_neg, integral_const_mul, neg_neg]

/-- The polynomial formula for higher derivatives away from the knot. -/
theorem iteratedDeriv_truncatedPower (a : ℝ) (r d : ℕ) (hr : r ≤ d) {y : ℝ} (hy : y ≠ a) :
    iteratedDeriv r (truncatedPower a d) y =
      (-1 : ℝ)^r * (d.descFactorial r : ℝ) * truncatedPower a (d-r) y := by
  induction r generalizing d with
  | zero => simp
  | succ r ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have he : deriv (truncatedPower a (d+1)) =ᶠ[𝓝 y]
        fun z => -(d+1 : ℝ) * truncatedPower a d z := by
      filter_upwards [eventually_ne_nhds hy] with z hz
      exact (hasDerivAt_truncatedPower_succ a z d hz).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq r, iteratedDeriv_const_mul_field,
      ih d (by omega), Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub]
    push_cast
    rw [pow_succ]
    ring

/-- The repeated weak integration by parts holds through the last power,
whose pointwise representative is an indicator. -/
theorem integral_truncatedPower_mul_iteratedDeriv (a : ℝ) (r d : ℕ) (hr : r ≤ d) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, truncatedPower a d x * iteratedDeriv r f x) =
      (d.descFactorial r : ℝ) * ∫ x, truncatedPower a (d-r) x * f x := by
  have hs' (m : ℕ) : HasCompactSupport (iteratedDeriv m f) := by
    induction m with
    | zero => exact hs
    | succ m hm => rw [iteratedDeriv_succ]; exact hm.deriv
  induction r generalizing d with
  | zero => simp
  | succ r ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hF : ContDiff ℝ 1 (iteratedDeriv r f) :=
      ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := r)).mp
        (hf.of_le (by simp))).2
    rw [iteratedDeriv_succ, integral_truncatedPower_mul_deriv a d hF (hs' r),
      ih d (by omega), Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub]
    push_cast
    ring

private theorem integrable_truncatedPower_mul_of_compactSupport (a : ℝ) (q : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => truncatedPower a q x * f x) := by
  have h : Integrable (fun x => (a-x)^q * f x) :=
    ((continuous_const.sub continuous_id).pow q |>.mul hf).integrable_of_hasCompactSupport hs.mul_left
  refine (h.indicator (measurableSet_Iio (a := a))).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x < a <;> simp [truncatedPower, hx, indicator_apply]

variable {ι : Type*} [DecidableEq ι]

theorem iteratedDeriv_explicitSpline_apply (s : Finset ι) (b : ι → ℝ) (r : ℕ)
    (hr : r ≤ s.card-2) {y : ℝ} (hy : ∀ i ∈ s, y ≠ b i) :
    iteratedDeriv r (explicitSpline s b) y =
      (s.card-1 : ℕ) * ∑ i ∈ s,
        (((-1 : ℝ)^r * ((s.card-2).descFactorial r : ℝ)) *
          truncatedPower (b i) (s.card-2-r) y) / splineDenominator s b i := by
  unfold explicitSpline
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_div_const]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDeriv_truncatedPower _ _ _ hr (hy i hi)]
  · intro i hi
    exact ((contDiffAt_truncatedPower (b i) y _ (hy i hi)).div_const _).of_le (by simp)

private theorem ae_off_knots (s : Finset ι) (b : ι → ℝ) :
    ∀ᵐ y : ℝ ∂volume, ∀ i ∈ s, y ≠ b i := by
  apply (Filter.eventually_all_finset s).mpr
  intro i hi
  rw [ae_iff, show {y : ℝ | ¬ y ≠ b i} = {b i} by ext y; simp]
  exact measure_singleton (b i)

private theorem measurable_truncatedPower (a : ℝ) (q : ℕ) : Measurable (truncatedPower a q) := by
  exact (measurable_const.sub measurable_id).pow_const q |>.ite measurableSet_Iio measurable_const

theorem measurable_iteratedDeriv_explicitSpline (s : Finset ι) (b : ι → ℝ) (r : ℕ)
    (hr : r ≤ s.card-2) : Measurable (iteratedDeriv r (explicitSpline s b)) := by
  let F (y : ℝ) := ((s.card-1 : ℕ) : ℝ) * ∑ i ∈ s,
    (((-1 : ℝ)^r * ((s.card-2).descFactorial r : ℝ)) *
      truncatedPower (b i) (s.card-2-r) y) / splineDenominator s b i
  have hF : Measurable F :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const.mul (measurable_truncatedPower _ _)).div_const _)
  apply hF.measurable_of_countable_ne
  refine (s.finite_toSet.image b).countable.mono fun y hy => ?_
  by_contra hmem
  exact hy (iteratedDeriv_explicitSpline_apply s b r hr
    (fun i hi he => hmem ⟨i, hi, he.symm⟩)).symm

private theorem sum_pow_div_splineDenominator_eq_zero (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) (hs : 2 ≤ s.card) (q : ℕ) (hq : q ≤ s.card-2) (y : ℝ) :
    (∑ i ∈ s, (b i-y)^q / splineDenominator s b i) = 0 := by
  let Q := (Polynomial.X - Polynomial.C y)^q
  have hQ : Q.degree = (q : WithBot ℕ) := by
    simp only [Q, Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
  have hD : Q.degree < ((s.card-1 : ℕ) : WithBot ℕ) := by
    rw [hQ]
    exact_mod_cast (show q < s.card-1 by omega)
  have hD' : Q.degree < s.card := by
    rw [hQ]
    exact_mod_cast (show q < s.card by omega)
  have he := Lagrange.coeff_eq_sum hb hD'
  have hz := Polynomial.coeff_eq_zero_of_degree_lt hD
  rw [hz] at he
  simpa only [Q, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, splineDenominator] using he.symm

/-- An explicit spline is zero strictly to the left of all its knots. -/
theorem explicitSpline_eq_zero_of_lt_knots (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) (hs : 2 ≤ s.card) {y : ℝ} (hy : ∀ i ∈ s, y < b i) :
    explicitSpline s b y = 0 := by
  unfold explicitSpline
  have hsum : (∑ i ∈ s, truncatedPower (b i) (s.card-2) y / splineDenominator s b i) =
      ∑ i ∈ s, (b i - y)^(s.card-2) / splineDenominator s b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [truncatedPower, ite_eq_left (hy i hi)]
  rw [hsum, sum_pow_div_splineDenominator_eq_zero s b hb hs _ le_rfl, mul_zero]

/-- Piecewise derivatives through the degree of the spline are integrable.
Lagrange interpolation cancels the polynomial on the left of all knots. -/
theorem integrable_iteratedDeriv_explicitSpline (s : Finset ι) (b : ι → ℝ) (r : ℕ)
    (hb : Set.InjOn b s) (hs : 2 ≤ s.card) (hr : r ≤ s.card-2) :
    Integrable (iteratedDeriv r (explicitSpline s b)) := by
  let q := s.card-2-r
  let F (y : ℝ) := ∑ i ∈ s, truncatedPower (b i) q y / splineDenominator s b i
  let c := ((s.card-1 : ℕ) : ℝ) * (-1 : ℝ)^r * ((s.card-2).descFactorial r : ℝ)
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => |b i|)
    (Finset.card_pos.mp (by omega))
  let A := |b i₀|
  let B := Icc (-A) A
  have hzero (y : ℝ) (hy : y ∉ B) : F y = 0 := by
    change ¬(-A ≤ y ∧ y ≤ A) at hy
    by_cases hleft : y < -A
    · unfold F
      refine (Finset.sum_congr rfl fun i hi => ?_).trans
        (sum_pow_div_splineDenominator_eq_zero s b hb hs q (by omega) y)
      have hlt : y < b i := hleft.trans_le (neg_le_of_abs_le (hmax i hi))
      rw [truncatedPower, ite_eq_left hlt]
    · have hright : A < y := lt_of_not_ge fun h => hy ⟨le_of_not_gt hleft, h⟩
      unfold F
      apply Finset.sum_eq_zero
      intro i hi
      have hlt : b i < y := (le_trans (le_abs_self _) (hmax i hi)).trans_lt hright
      rw [truncatedPower, ite_eq_right hlt.not_gt, zero_div]
  have hB : IntegrableOn F B := by
    apply integrable_finsetSum
    intro i hi
    have hcont : Continuous (fun x : ℝ => (b i-x)^q / splineDenominator s b i) :=
      ((continuous_const.sub continuous_id).pow q).div_const _
    refine ((hcont.continuousOn.integrableOn_compact isCompact_Icc).indicator
      (measurableSet_Iio (a := b i))).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x < b i <;> simp [truncatedPower, hx, Set.indicator_apply]
  have hI : Integrable F := by
    refine (hB.integrable_indicator measurableSet_Icc).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B <;> simp [Set.indicator_apply, hx, hzero]
  refine (hI.const_mul c).congr ?_
  filter_upwards [ae_off_knots s b] with y hy
  rw [iteratedDeriv_explicitSpline_apply s b r hr hy]
  simp only [c, F, mul_assoc, Finset.mul_sum, mul_div_assoc]
  rfl

/-- The distributional derivative of a scalar spline through its full
piecewise polynomial degree equals its classical derivative off the knots. -/
theorem integral_iteratedDeriv_explicitSpline_mul (s : Finset ι) (b : ι → ℝ) (r : ℕ)
    (hr : r ≤ s.card-2) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, iteratedDeriv r (explicitSpline s b) x * f x) =
      (-1 : ℝ)^r * ∫ x, explicitSpline s b x * iteratedDeriv r f x := by
  have hs' (m : ℕ) : HasCompactSupport (iteratedDeriv m f) := by
    induction m with
    | zero => exact hs
    | succ m hm => rw [iteratedDeriv_succ]; exact hm.deriv
  let d := s.card-2
  let u := ((s.card-1 : ℕ) : ℝ)
  let c := (-1 : ℝ)^r
  let W (i : ι) := (splineDenominator s b i)⁻¹
  let L (i : ι) (x : ℝ) := truncatedPower (b i) (d-r) x * f x
  let R (i : ι) (x : ℝ) := truncatedPower (b i) d x * iteratedDeriv r f x
  have hL (i : ι) : Integrable (L i) :=
    integrable_truncatedPower_mul_of_compactSupport _ _ hf.continuous hs
  have hR (i : ι) : Integrable (R i) :=
    integrable_truncatedPower_mul_of_compactSupport _ _
      (hf.continuous_iteratedDeriv r (by simp)) (hs' r)
  have he (i : ι) : (∫ x, R i x) = (d.descFactorial r : ℝ) * ∫ x, L i x :=
    integral_truncatedPower_mul_iteratedDeriv (b i) r d hr hf hs
  calc
    _ = ∫ x, u * ∑ i ∈ s, (c * W i) * ((d.descFactorial r : ℝ) * L i x) := by
      apply integral_congr_ae
      filter_upwards [ae_off_knots s b] with x hx
      rw [iteratedDeriv_explicitSpline_apply s b r hr hx, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [W, L, c, d, div_eq_mul_inv]
      ring
    _ = u * ∑ i ∈ s, (c * W i) * ∫ x, R i x := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => ((hL i).const_mul _).const_mul _)]
      simp_rw [integral_const_mul, he]
    _ = c * ∫ x, explicitSpline s b x * iteratedDeriv r f x := by
      have hfun : (fun x => explicitSpline s b x * iteratedDeriv r f x) =
          fun x => u * ∑ i ∈ s, W i * R i x := by
        funext x
        rw [explicitSpline, mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        simp only [R, W, d, div_eq_mul_inv]
        ring
      rw [hfun, integral_const_mul, integral_finsetSum _ (fun i _ => (hR i).const_mul _)]
      simp only [integral_const_mul, Finset.mul_sum, ← mul_assoc]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end ISDE.Approximation
