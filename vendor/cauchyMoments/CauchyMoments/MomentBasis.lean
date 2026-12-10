/- Gamma-shift polynomial basis for arXiv:2009.04752v2 equation (34). -/
module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed polynomial for normalized monomial integrals

`gammaMomentBasis s j r` is the product (k+1/2)_j (s-k-1/2)_r.
The positive-real-part parameter domain keeps the Gamma denominator in
`betaMomentPolynomial` away from its poles. For fixed s,m,p, this construction
is a single polynomial in k; it is not chosen separately for each exponent.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def gammaMomentBasis (s : ℂ) (j r : ℕ) : ℂ[X] :=
  (ascPochhammer ℂ j).comp (X + C (1/2)) *
    (ascPochhammer ℂ r).comp (C (s - 1/2) - X)

@[expose] def betaMomentPolynomial (s : ℂ) (_hs : 0 < s.re) (m : ℕ)
    (p : ℂ[X]) : ℂ[X] :=
  C ((2 * Complex.Gamma (s + (m : ℂ)))⁻¹) *
    ∑ j ∈ Finset.range (m + 1), C (p.coeff j) * gammaMomentBasis s j (m-j)

theorem betaMomentPolynomial_denominator_ne_zero (s : ℂ) (hs : 0 < s.re) (m : ℕ) :
    2 * Complex.Gamma (s + (m : ℂ)) ≠ 0 := by
  apply mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.add_re, Complex.natCast_re]
  exact add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg m)

theorem betaMomentPolynomial_zero (s : ℂ) (hs : 0 < s.re) (m : ℕ) :
    betaMomentPolynomial s hs m 0 = 0 := by
  simp only [betaMomentPolynomial, coeff_zero, map_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

theorem gammaMomentBasis_zero_zero (s : ℂ) : gammaMomentBasis s 0 0 = 1 := by
  simp only [gammaMomentBasis, ascPochhammer_zero, one_comp, mul_one]

theorem betaMomentPolynomial_zero_size (s : ℂ) (hs : 0 < s.re) (p : ℂ[X]) :
    betaMomentPolynomial s hs 0 p = C (p.coeff 0 / (2 * Complex.Gamma s)) := by
  simp only [betaMomentPolynomial, Nat.zero_add, Finset.sum_range_one, Nat.sub_self,
    gammaMomentBasis_zero_zero, mul_one, Nat.cast_zero, add_zero, ← C_mul]
  congr 1
  exact inv_mul_eq_div _ _

theorem gammaMomentBasis_eval (s k : ℂ) (j r : ℕ) :
    (gammaMomentBasis s j r).eval k =
    (ascPochhammer ℂ j).eval (k + 1/2) *
      (ascPochhammer ℂ r).eval (s - k - 1/2) := by
  simp only [gammaMomentBasis, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_sub]
  congr 2
  ring

theorem natDegree_gammaMomentBasis_le (s : ℂ) (j r : ℕ) :
    (gammaMomentBasis s j r).natDegree ≤ j+r := by
  have hlin : (C (s - 1/2) - X : ℂ[X]).natDegree = 1 := by
    rw [show (C (s - 1/2) - X : ℂ[X]) = -(X - C (s - 1/2)) by ring,
      natDegree_neg, natDegree_X_sub_C]
  rw [gammaMomentBasis]
  apply natDegree_mul_le.trans
  simp only [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C,
    hlin, mul_one, le_refl]

theorem natDegree_betaMomentPolynomial_le (s : ℂ) (hs : 0 < s.re) (m : ℕ)
    (p : ℂ[X]) : (betaMomentPolynomial s hs m p).natDegree ≤ m := by
  rw [betaMomentPolynomial]
  refine (natDegree_C_mul_le _ _).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans ?_
  have hjm : j ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  simpa only [Nat.add_sub_of_le hjm] using natDegree_gammaMomentBasis_le s j (m-j)

theorem Gamma_add_nat_of_re_pos (z : ℂ) (hz : 0 < z.re) (j : ℕ) :
    Complex.Gamma (z + (j : ℂ)) =
      (ascPochhammer ℂ j).eval z * Complex.Gamma z := by
  have hne : ∀ l : ℕ, z ≠ -(l : ℂ) := by
    intro l heq
    have hzero : z.re ≤ 0 := by
      rw [heq, Complex.neg_re, Complex.natCast_re]
      exact neg_nonpos.mpr (Nat.cast_nonneg l)
    exact (not_le_of_gt hz) hzero
  exact (div_eq_iff (Complex.Gamma_ne_zero_of_re_pos hz)).mp
    (Complex.Gamma_add_nat_div_Gamma_eq (n := j) z hne)

theorem gammaMomentBasis_eval_eq_gamma_ratio (s k : ℂ) (j r : ℕ)
    (hk : 0 < (k + 1/2).re) (hsk : 0 < (s-k-1/2).re) :
    (gammaMomentBasis s j r).eval k =
    Complex.Gamma (k + 1/2 + (j : ℂ)) *
      Complex.Gamma (s-k-1/2+(r : ℂ)) /
      (Complex.Gamma (k+1/2) * Complex.Gamma (s-k-1/2)) := by
  rw [gammaMomentBasis_eval, Gamma_add_nat_of_re_pos _ hk,
    Gamma_add_nat_of_re_pos _ hsk]
  have ha := Complex.Gamma_ne_zero_of_re_pos hk
  have hb := Complex.Gamma_ne_zero_of_re_pos hsk
  apply (eq_div_iff (mul_ne_zero ha hb)).mpr
  ring

end CauchyMoments
end
