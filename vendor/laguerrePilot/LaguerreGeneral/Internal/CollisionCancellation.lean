module

public import LaguerreGeneral.Internal.PolynomialCalculus
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- A polynomial minus the polynomial obtained by swapping two variables is
always divisible by their difference. -/
lemma X_sub_X_dvd_sub_rename_swap (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣
      p - MvPolynomial.rename (Equiv.swap i j) p := by
  have hX (k : Fin n) : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ∣
      MvPolynomial.X k - MvPolynomial.X (Equiv.swap i j k) := by
    by_cases hki : k = i
    · subst k
      rw [Equiv.swap_apply_left]
    · by_cases hkj : k = j
      · subst k
        rw [Equiv.swap_apply_right, show (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℝ) =
          -(MvPolynomial.X i - MvPolynomial.X j) by ring]
        exact dvd_neg.mpr dvd_rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
        exact dvd_zero _
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, show p + q - (MvPolynomial.rename (Equiv.swap i j) p + MvPolynomial.rename (Equiv.swap i j) q) =
      (p - MvPolynomial.rename (Equiv.swap i j) p) + (q - MvPolynomial.rename (Equiv.swap i j) q) by ring]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.rename_X]
    rw [show p * MvPolynomial.X k - MvPolynomial.rename (Equiv.swap i j) p *
        MvPolynomial.X (Equiv.swap i j k) =
      (p - MvPolynomial.rename (Equiv.swap i j) p) * MvPolynomial.X k +
        MvPolynomial.rename (Equiv.swap i j) p * (MvPolynomial.X k - MvPolynomial.X (Equiv.swap i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hX k) _)

/-- Pairing the two ordered interaction terms gives a genuinely polynomial
numerator divisible by the collision factor, for every symmetric input. -/
lemma X_sub_X_dvd_weighted_pderiv_sub (n m : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) (i j : Fin n) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣
      MvPolynomial.X i ^ m * MvPolynomial.pderiv i p -
        MvPolynomial.X j ^ m * MvPolynomial.pderiv j p := by
  have hrename : MvPolynomial.rename (Equiv.swap i j)
      (MvPolynomial.X i ^ m * MvPolynomial.pderiv i p) =
        MvPolynomial.X j ^ m * MvPolynomial.pderiv j p := by
    rw [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left,
      ← MvPolynomial.pderiv_rename (Equiv.swap i j).injective i p,
      hp (Equiv.swap i j), Equiv.swap_apply_left]
  have hd := X_sub_X_dvd_sub_rename_swap n (MvPolynomial.X i ^ m * MvPolynomial.pderiv i p) i j
  rw [hrename] at hd
  exact hd

/-- A polynomial representative for a single paired interaction quotient,
with evaluation equal to the literal rational expression away from collision. -/
lemma exists_pair_interaction_polynomial (n m : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) (i j : Fin n) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      MvPolynomial.X i ^ m * MvPolynomial.pderiv i p -
        MvPolynomial.X j ^ m * MvPolynomial.pderiv j p =
          (MvPolynomial.X i - MvPolynomial.X j) * q ∧
      ∀ x : Fin n → ℝ, x i ≠ x j →
        ((x i) ^ m * partialExpr n i (fun y => MvPolynomial.eval y p) x -
          (x j) ^ m * partialExpr n j (fun y => MvPolynomial.eval y p) x) / (x i - x j) =
            MvPolynomial.eval x q := by
  obtain ⟨q, hq⟩ := X_sub_X_dvd_weighted_pderiv_sub n m p hp i j
  refine ⟨q, hq, ?_⟩
  intro x hx
  rw [partialExpr_polynomial_eval, partialExpr_polynomial_eval]
  have he := congrArg (MvPolynomial.eval x) hq
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X] at he
  rw [he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]

end LaguerreGeneral.Internal
