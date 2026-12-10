module

public import LaguerreGeneral.Internal.GeneratorPolynomials
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Every surviving derivative monomial comes from an original monomial of
exactly one larger total degree. -/
lemma pderiv_support_degree_succ_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (s : Fin n →₀ ℕ) (hs : s ∈ (MvPolynomial.pderiv i p).support) :
    s.sum (fun _ e => e) + 1 ≤ p.totalDegree := by
  have hc : p.coeff (s + Finsupp.single i 1) ≠ 0 := by
    apply left_ne_zero_of_mul
    simpa only [MvPolynomial.coeff_pderiv] using MvPolynomial.mem_support_iff.mp hs
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  exact h

lemma totalDegree_pderiv_succ_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (hi : MvPolynomial.pderiv i p ≠ 0) :
    (MvPolynomial.pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  obtain ⟨s, hs, hmax⟩ := (MvPolynomial.pderiv i p).support.exists_mem_eq_sup (by simpa using hi)
    (fun s => s.sum (fun _ e => e))
  simpa only [MvPolynomial.totalDegree, hmax] using pderiv_support_degree_succ_le n p i s hs

lemma totalDegree_pderiv_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  by_cases hi : MvPolynomial.pderiv i p = 0
  · simp only [hi, MvPolynomial.totalDegree_zero, Nat.zero_le]
  · have h := totalDegree_pderiv_succ_le n p i hi
    omega

lemma totalDegree_b1Polynomial_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (b1Polynomial n p).totalDegree ≤ p.totalDegree - 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact totalDegree_pderiv_le n p i

lemma totalDegree_eulerPolynomial_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (eulerPolynomial n p).totalDegree ≤ p.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  by_cases hi : MvPolynomial.pderiv i p = 0
  · simp only [hi, mul_zero, MvPolynomial.totalDegree_zero, Nat.zero_le]
  · have h := MvPolynomial.totalDegree_mul (MvPolynomial.X i) (MvPolynomial.pderiv i p)
    rw [MvPolynomial.totalDegree_X] at h
    have hd := totalDegree_pderiv_succ_le n p i hi
    omega

lemma totalDegree_powerDiffusionPolynomial_le (n m : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (powerDiffusionPolynomial n m p).totalDegree ≤ p.totalDegree + m - 2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  by_cases hi : MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0
  · simp only [hi, mul_zero, MvPolynomial.totalDegree_zero, Nat.zero_le]
  · have hfirst : MvPolynomial.pderiv i p ≠ 0 := fun h => by
      apply hi
      rw [h, map_zero]
    have h1 := totalDegree_pderiv_succ_le n p i hfirst
    have h2 := totalDegree_pderiv_succ_le n (MvPolynomial.pderiv i p) i hi
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.X i ^ m)
      (MvPolynomial.pderiv i (MvPolynomial.pderiv i p))
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega

end LaguerreGeneral.Internal
