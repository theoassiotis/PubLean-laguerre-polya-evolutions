module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! An explicit energy estimate on the positive axis for the Laguerre normal form. -/

@[expose] public section

open Set

namespace InverseWishart

/-- The Laguerre normal form has uniformly bounded energy wherever its explicit
integrating factor is bounded. This uses only first derivatives of two functions. -/
theorem laguerre_energy_bound (ν : ℝ) {ell : ℝ} (hell : 0 < ell)
    {v w : ℝ → ℝ} (hv : ∀ s : ℝ, 0 < s → HasDerivAt v (w s) s)
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w
      (-(1 + (1 / 4 - ν^2) / s^2 - s^2 / (16 * ell^2)) * v s) s)
    {t : ℝ} (ht : 1 ≤ t) :
    v t ^ 2 ≤ (v 1 ^ 2 + w 1 ^ 2) *
      Real.exp (|1 / 4 - ν^2| * (1 - t⁻¹) + (t^3 - 1) / (48 * ell^2)) := by
  let d := 1 / 4 - ν^2
  let E := fun s => v s ^ 2 + w s ^ 2
  let G := fun s => |d| * (1 - s⁻¹) + (s^3 - 1) / (48 * ell^2)
  let b := fun s => |d| / s^2 + s^2 / (16 * ell^2)
  let q := fun s => 1 + d / s^2 - s^2 / (16 * ell^2)
  have hG (s : ℝ) (hs : 0 < s) : HasDerivAt G (b s) s := by
    have h₁ := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_inv hs.ne')).const_mul |d|
    have h₂ := (((hasDerivAt_id s).pow 3).sub (hasDerivAt_const s (1 : ℝ))).div_const (48 * ell^2)
    convert h₁.add h₂ using 1
    · rfl
    · change b s = |d| * (0 - -(s^2)⁻¹) + (3 * s^2 * 1 - 0) / (48 * ell^2)
      dsimp [b]
      field_simp [hell.ne', hs.ne']
      ring
  have hE (s : ℝ) (hs : 0 < s) :
      HasDerivAt E (2 * v s * w s * (1 - q s)) s := by
    convert ((hv s hs).pow 2).add ((hw s hs).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    dsimp [q, d]
    ring
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun s => Real.exp (-G s) * E s)
        (Real.exp (-G s) * (2 * v s * w s * (1 - q s) - b s * E s)) s := by
    convert (hG s hs).neg.exp.mul (hE s hs) using 1
    simp only [Pi.neg_apply]
    ring
  have hq (s : ℝ) : |1 - q s| ≤ b s := by
    have h := abs_add_le (-(d / s^2)) (s^2 / (16 * ell^2))
    simp only [abs_neg, abs_div, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg (show 0 ≤ s^2 / (16 * ell^2) by positivity)] at h
    convert h using 1
    congr 1
    dsimp only [q]
    ring
  have hsign (s : ℝ) : 2 * v s * w s * (1 - q s) - b s * E s ≤ 0 := by
    apply sub_nonpos.mpr
    have hs : |2 * v s * w s| ≤ E s := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [E]
      nlinarith [sq_nonneg (|v s| - |w s|), sq_abs (v s), sq_abs (w s)]
    calc
      _ ≤ |2 * v s * w s * (1 - q s)| := le_abs_self _
      _ = |2 * v s * w s| * |1 - q s| := abs_mul _ _
      _ ≤ E s * b s := mul_le_mul hs (hq s) (abs_nonneg _) (by dsimp [E]; positivity)
      _ = _ := mul_comm _ _
  have ha : AntitoneOn (fun s => Real.exp (-G s) * E s) (Ici (1 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun s hs => (hderiv s (zero_lt_one.trans_le hs)).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (zero_lt_one.trans_le (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hderiv s (zero_lt_one.trans_le (interior_subset hs))).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hsign s)
  have h : Real.exp (-G t) * E t ≤ Real.exp (-G 1) * E 1 := ha (mem_Ici.mpr le_rfl) ht ht
  have hG₁ : G 1 = 0 := by simp [G]
  rw [hG₁, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at h
  have he := (inv_mul_le_iff₀ (Real.exp_pos (G t))).mp h
  calc
    v t ^ 2 ≤ E t := le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ E 1 * Real.exp (G t) := by simpa only [mul_comm] using he

end InverseWishart
