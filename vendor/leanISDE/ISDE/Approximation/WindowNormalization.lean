import ISDE.Approximation.FiniteSplineDensities
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The binomial and distant-gap normalization in the rank step of
Olshanski, arXiv:1302.7116v1, Theorem 3.3. -/

open Finset
open scoped BigOperators

namespace ISDE.Approximation

/-- The scalar factor of the consecutive-window determinant, with the
distant gaps grouped by their right endpoint. -/
noncomputable def windowNormalizer (b : ℕ → ℝ) (n K : ℕ) : ℝ :=
  ∏ i : Fin K, ((n+i.val).choose i.val : ℝ) /
    ∏ l ∈ Finset.range i.val, (b l - b (n+i.val))

private theorem choose_rankStep (n i : ℕ) :
    (n+i+1).choose (i+1) * (i+1) = (n+i+1).choose i * (n+1) := by
  simpa only [show n+i+1-i = n+1 by omega] using Nat.choose_succ_right_eq (n+i+1) i

/-- In the rank step the normalization from the adjacent link and the
row factors from (25) cancel exactly the old shortest distant gaps. -/
theorem windowNormalizer_rankStep (b : ℕ → ℝ) (n K : ℕ)
    (hgap : ∀ i : Fin K, b i.val ≠ b (n+i.val+1)) :
    windowNormalizer b n (K+1) * (K.factorial : ℝ) *
      (∏ i : Fin K, (b i.val - b (n+i.val+1)) / ((n : ℝ)+1)) =
      windowNormalizer b (n+1) K := by
  have hfact : (K.factorial : ℝ) = ∏ i : Fin K, ((i.val : ℝ)+1) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
    exact (Fin.prod_univ_eq_prod_range (fun i : ℕ => (i : ℝ)+1) K).symm
  unfold windowNormalizer
  rw [hfact, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, range_zero, prod_empty,
    div_one, one_mul, Fin.val_succ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have he : n+i.val+1 = (n+1)+i.val := by omega
  have he' : n+(i.val+1) = (n+1)+i.val := by omega
  rw [he, he', Finset.prod_range_succ]
  have hi : b i.val - b (n+1+i.val) ≠ 0 := by
    rw [show n+1+i.val = n+i.val+1 by omega]
    exact sub_ne_zero.mpr (hgap i)
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  have hc : ((n+1+i.val).choose (i.val+1) : ℝ) * ((i.val : ℝ)+1) =
      ((n+1+i.val).choose i.val : ℝ) * ((n : ℝ)+1) := by
    have h := choose_rankStep n i.val
    rw [show n+i.val+1 = n+1+i.val by omega] at h
    exact_mod_cast h
  rw [div_mul_eq_mul_div, hc, div_mul_div_comm]
  by_cases hprod : (∏ l ∈ Finset.range i.val, (b l - b (n+1+i.val))) = 0
  · simp [hprod]
  · field_simp

end ISDE.Approximation
