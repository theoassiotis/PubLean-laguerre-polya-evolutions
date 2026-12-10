module

public import LaguerreGeneral.Internal.PolynomialDegreeCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma weighted_pderiv_totalDegree_le (n m : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : 0 < p.totalDegree) (i : Fin n) :
    (MvPolynomial.X i ^ m * MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree + m - 1 := by
  by_cases hi : MvPolynomial.pderiv i p = 0
  · simp only [hi, mul_zero, MvPolynomial.totalDegree_zero, Nat.zero_le]
  · have hd := totalDegree_pderiv_succ_le n p i hi
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.X i ^ m) (MvPolynomial.pderiv i p)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega

lemma totalDegree_collision_factor (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ).totalDegree = 1 := by
  apply le_antisymm
  · simpa only [MvPolynomial.totalDegree_X, max_self] using
      MvPolynomial.totalDegree_sub (MvPolynomial.X (R := ℝ) i) (MvPolynomial.X j)
  · have hcoeff : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ).coeff
        (Finsupp.single i 1) ≠ 0 := by
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, ite_true]
      have hsingle : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
        intro h
        have hh := congrArg (fun f : Fin n →₀ ℕ => f i) h
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at hh
        omega
      simp only [Ne.symm hsingle, ite_false, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
    simpa only [Finsupp.sum_single_index] using
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)

/-- The paired interaction quotient lowers the numerator degree by the exact
linear collision factor; no division by a polynomial is totalized here. -/
lemma exists_pair_interaction_polynomial_degree (n m : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) (i j : Fin n) (hij : i ≠ j) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      MvPolynomial.X i ^ m * MvPolynomial.pderiv i p -
        MvPolynomial.X j ^ m * MvPolynomial.pderiv j p = (MvPolynomial.X i - MvPolynomial.X j) * q ∧
      q.totalDegree ≤ p.totalDegree + m - 2 ∧
      ∀ x : Fin n → ℝ, x i ≠ x j →
        ((x i) ^ m * partialExpr n i (fun y => MvPolynomial.eval y p) x -
          (x j) ^ m * partialExpr n j (fun y => MvPolynomial.eval y p) x) / (x i - x j) =
            MvPolynomial.eval x q := by
  obtain ⟨q, hq, heval⟩ := exists_pair_interaction_polynomial n m p hp i j
  refine ⟨q, hq, ?_, heval⟩
  by_cases hq0 : q = 0
  · simp only [hq0, MvPolynomial.totalDegree_zero, Nat.zero_le]
  have hfactor : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ≠ 0 :=
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)
  have hprod := MvPolynomial.totalDegree_mul_of_isDomain hfactor hq0
  rw [totalDegree_collision_factor n i j hij, ← hq] at hprod
  by_cases hd : p.totalDegree = 0
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, p = MvPolynomial.C c :=
      ⟨p.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd⟩
    rw [hc, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, mul_zero, mul_zero, sub_self] at hq
    exact False.elim (mul_ne_zero hfactor hq0 hq.symm)
  · have hi := weighted_pderiv_totalDegree_le n m p (Nat.pos_of_ne_zero hd) i
    have hj := weighted_pderiv_totalDegree_le n m p (Nat.pos_of_ne_zero hd) j
    have hsub := MvPolynomial.totalDegree_sub
      (MvPolynomial.X i ^ m * MvPolynomial.pderiv i p)
      (MvPolynomial.X j ^ m * MvPolynomial.pderiv j p)
    omega

end LaguerreGeneral.Internal
