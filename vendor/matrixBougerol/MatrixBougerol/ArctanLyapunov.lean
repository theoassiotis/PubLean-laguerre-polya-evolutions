module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Bounded arctangent Lyapunov calculus for nonnegative scalar states.
All statements are ordinary real calculus or finite coefficient inequalities;
no stochastic moment, Itô formula, or uniqueness result is assumed. -/

@[expose] public section

open scoped BigOperators NNReal

namespace MatrixBougerol.ArctanLyapunov

noncomputable def dg (x : ℝ) : ℝ := 1 / (1 + x ^ 2)
noncomputable def ddg (x : ℝ) : ℝ := -2 * x / (1 + x ^ 2) ^ 2

lemma denominator_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

lemma hasDerivAt_arctan (x : ℝ) : HasDerivAt Real.arctan (dg x) x := Real.hasDerivAt_arctan x

lemma hasDerivAt_dg (x : ℝ) : HasDerivAt dg (ddg x) x := by
  have hd : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    exact h2.const_add 1
  convert hd.inv (ne_of_gt (denominator_pos x)) using 1
  · funext y
    simp [dg, one_div]
  · simp [ddg, neg_mul]

lemma contDiff_arctan_two : ContDiff ℝ 2 Real.arctan := Real.contDiff_arctan

lemma continuous_dg : Continuous dg := by
  unfold dg
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun x => ne_of_gt (denominator_pos x))
lemma continuous_ddg : Continuous ddg := by
  unfold ddg
  exact (continuous_const.mul continuous_id).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
    (fun x => pow_ne_zero 2 (ne_of_gt (denominator_pos x)))

lemma dg_nonneg (x : ℝ) : 0 ≤ dg x := le_of_lt (one_div_pos.mpr (denominator_pos x))

lemma dg_le_one (x : ℝ) : dg x ≤ 1 := by
  rw [dg, div_le_one (denominator_pos x)]
  nlinarith [sq_nonneg x]

lemma norm_dg_le_one (x : ℝ) : ‖dg x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (dg_nonneg x)] using dg_le_one x

lemma abs_ddg_eq (x : ℝ) : |ddg x| = 2 * |x| / (1 + x ^ 2) ^ 2 := by
  simp [ddg, abs_div, abs_mul, abs_of_pos (denominator_pos x)]

lemma norm_ddg_le_two (x : ℝ) : ‖ddg x‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_ddg_eq, div_le_iff₀ (sq_pos_of_pos (denominator_pos x))]
  have hx : |x| ≤ 1 + x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]
  nlinarith [sq_nonneg (x ^ 2)]

lemma arctan_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx

lemma norm_arctan_le_pi_div_two (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩).le

lemma arctan_eq_zero_iff (x : ℝ) : Real.arctan x = 0 ↔ x = 0 := Real.arctan_eq_zero_iff

lemma mul_dg_le_one (x : ℝ) (_hx : 0 ≤ x) : x * dg x ≤ 1 := by
  rw [dg, mul_one_div, div_le_one (denominator_pos x)]
  nlinarith [sq_nonneg (x-1)]

lemma mul_dg_le_arctan (x : ℝ) (hx : 0 ≤ x) : x * dg x ≤ Real.arctan x := by
  have hp : Real.sin (Real.arctan x) * Real.cos (Real.arctan x) = x / (1+x^2) := by
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, ← pow_two,
      Real.sq_sqrt (le_of_lt (denominator_pos x))]
  have hs := Real.sin_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (arctan_nonneg x hx))
  rw [Real.sin_two_mul, mul_assoc, hp] at hs
  unfold dg
  rw [mul_one_div]
  linarith

lemma ddg_nonpos (x : ℝ) (hx : 0 ≤ x) : ddg x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

lemma abs_ddg_mul_sq_le_two (x : ℝ) (hx : 0 ≤ x) : |ddg x| * x ^ 2 ≤ 2 := by
  rw [abs_ddg_eq, abs_of_nonneg hx, div_mul_eq_mul_div,
    div_le_iff₀ (sq_pos_of_pos (denominator_pos x))]
  nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x ^ 2)]

lemma transformed_noise_bound (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0) (k : ℝ)
    (hk : |k| ≤ (D : ℝ) * x) : |dg x * k| ≤ (D : ℝ) := by
  rw [abs_mul, abs_of_nonneg (dg_nonneg x)]
  calc
    _ ≤ dg x * ((D : ℝ) * x) := mul_le_mul_of_nonneg_left hk (dg_nonneg x)
    _ = (D : ℝ) * (x * dg x) := by ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (mul_dg_le_one x hx) D.coe_nonneg

lemma sum_sq_bound {α : Type*} [Fintype α] (x : ℝ) (_hx : 0 ≤ x)
    (K : α → ℝ) (D : α → ℝ≥0) (hK : ∀ j, |K j| ≤ (D j : ℝ) * x) :
    ∑ j, (K j) ^ 2 ≤ (∑ j, (D j : ℝ) ^ 2) * x ^ 2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h := pow_le_pow_left₀ (abs_nonneg (K j)) (hK j) 2
  simpa only [sq_abs, mul_pow] using h

/-- The entire transformed drift is deterministically bounded in absolute value. -/
lemma transformed_drift_abs_bound {α : Type*} [Fintype α] (x : ℝ) (hx : 0 ≤ x)
    (b : ℝ) (K : α → ℝ) (C : ℝ≥0) (D : α → ℝ≥0)
    (hb : |b| ≤ (C : ℝ) * x) (hK : ∀ j, |K j| ≤ (D j : ℝ) * x) :
    |dg x * b + (1/2 : ℝ) * ddg x * (∑ j, (K j) ^ 2)| ≤
      (C : ℝ) + ∑ j, (D j : ℝ) ^ 2 := by
  have hs : 0 ≤ ∑ j, (D j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hquad : |(1/2 : ℝ) * ddg x * (∑ j, (K j) ^ 2)| ≤ ∑ j, (D j : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
      abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (K j))]
    calc
      _ ≤ (1/2 : ℝ) * |ddg x| * ((∑ j, (D j : ℝ) ^ 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_bound x hx K D hK) (by positivity)
      _ = (|ddg x| * x ^ 2 / 2) * (∑ j, (D j : ℝ) ^ 2) := by ring
      _ ≤ _ := by nlinarith [abs_ddg_mul_sq_le_two x hx]
  exact (abs_add_le _ _).trans (add_le_add (transformed_noise_bound x hx C b hb) hquad)

/-- Concavity removes the quadratic correction from the upper drift estimate. -/
lemma transformed_drift_le {α : Type*} [Fintype α] (x : ℝ) (hx : 0 ≤ x)
    (b : ℝ) (K : α → ℝ) (C : ℝ≥0) (hb : |b| ≤ (C : ℝ) * x) :
    dg x * b + (1/2 : ℝ) * ddg x * (∑ j, (K j) ^ 2) ≤ (C : ℝ) * Real.arctan x := by
  have hq : (1/2 : ℝ) * ddg x * (∑ j, (K j) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [ddg_nonpos x hx]) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hb' : b ≤ (C : ℝ) * x := (le_abs_self b).trans hb
  calc
    _ ≤ dg x * b := by linarith
    _ ≤ dg x * ((C : ℝ) * x) := mul_le_mul_of_nonneg_left hb' (dg_nonneg x)
    _ = (C : ℝ) * (x * dg x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_dg_le_arctan x hx) C.coe_nonneg

end MatrixBougerol.ArctanLyapunov
