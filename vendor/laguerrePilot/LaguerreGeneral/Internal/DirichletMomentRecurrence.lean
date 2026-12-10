module

public import LaguerreGeneral.Internal.PolynomialExpectation
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Raising any one exponent in a full Dirichlet mixed moment gives the exact
Gamma recurrence, including the omitted simplex coordinate. -/
lemma dirichletMomentExpr_update_succ (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (θ * ((n : ℝ) + 1) + ∑ j, (k j : ℝ)) *
        dirichletMomentExpr n θ (Function.update k i (k i + 1)) =
      (θ + (k i : ℝ)) * dirichletMomentExpr n θ k := by
  have hi : 0 < θ + (k i : ℝ) := add_pos_of_pos_of_nonneg hθ (Nat.cast_nonneg _)
  have hT : 0 < θ * ((n : ℝ) + 1) + ∑ j, (k j : ℝ) :=
    add_pos_of_pos_of_nonneg (mul_pos hθ (by positivity))
      (Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _))
  have hprod : (∏ j : Fin (n + 1), Real.Gamma (θ + (Function.update k i (k i + 1) j : ℝ))) =
      (θ + (k i : ℝ)) * ∏ j : Fin (n + 1), Real.Gamma (θ + (k j : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    have hrest : (∏ j ∈ Finset.univ.erase i, Real.Gamma (θ + (Function.update k i (k i + 1) j : ℝ))) =
        ∏ j ∈ Finset.univ.erase i, Real.Gamma (θ + (k j : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hi.ne',
      mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => Real.Gamma (θ + (k j : ℝ))) (Finset.mem_univ i)]
  have hsum : (∑ j : Fin (n + 1), (Function.update k i (k i + 1) j : ℝ)) =
      (∑ j : Fin (n + 1), (k j : ℝ)) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hrest : (∑ j ∈ Finset.univ.erase i, (Function.update k i (k i + 1) j : ℝ)) =
        ∑ j ∈ Finset.univ.erase i, (k j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Nat.cast_add, Nat.cast_one]
    rw [← Finset.add_sum_erase Finset.univ (fun j => (k j : ℝ)) (Finset.mem_univ i)]
    ring
  unfold dirichletMomentExpr
  rw [hprod, hsum, ← add_assoc, Real.Gamma_add_one hT.ne']
  field_simp [hT.ne', (Real.Gamma_pos_of_pos hθ).ne', (Real.Gamma_pos_of_pos hT).ne']

lemma simplexPolynomialExpectation_X_mul_monomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (d : Fin (n + 1) →₀ ℕ) (c : ℝ) (i : Fin (n + 1)) :
    (θ * ((n : ℝ) + 1) + ∑ j, (d j : ℝ)) *
        simplexPolynomialExpectation n θ hθ (MvPolynomial.X i * MvPolynomial.monomial d c) =
      (θ + (d i : ℝ)) * simplexPolynomialExpectation n θ hθ (MvPolynomial.monomial d c) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    simplexPolynomialExpectation_monomial, simplexPolynomialExpectation_monomial]
  have heq : ((Finsupp.single i 1 + d : Fin (n + 1) →₀ ℕ) : Fin (n + 1) → ℕ) =
      Function.update (d : Fin (n + 1) → ℕ) i (d i + 1) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Function.update_self]
      omega
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hji, zero_add,
        Function.update_of_ne hji]
  rw [heq]
  have h := dirichletMomentExpr_update_succ n θ hθ d i
  calc
    _ = c * ((θ * ((n : ℝ) + 1) + ∑ j, (d j : ℝ)) *
        dirichletMomentExpr n θ (Function.update (d : Fin (n + 1) → ℕ) i (d i + 1))) := by ring
    _ = c * ((θ + (d i : ℝ)) * dirichletMomentExpr n θ d) := by rw [h]
    _ = _ := by ring

end LaguerreGeneral.Internal
