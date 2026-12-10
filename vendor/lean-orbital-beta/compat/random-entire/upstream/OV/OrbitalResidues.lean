module

public import OV.DixonAnderson

/-! # Explicit inverse of the weighted interlacing-root map

For a simple top row, the weights are recovered by evaluating the monic
root polynomial at each top-row point and dividing by the delete-one product.
-/

@[expose] public section

open Polynomial Finset Set

namespace OV.Orbital

noncomputable def residueWeights {N : ℕ} (y : Tuple (N + 1)) (x : Tuple N)
    (j : Fin (N + 1)) : ℝ :=
  (rootPolynomial x).eval (y.x j) / ∏ k ∈ univ.erase j, (y.x j - y.x k)

theorem delete_product_ne_zero {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (j : Fin (N + 1)) :
    (∏ k ∈ univ.erase j, (y.x j - y.x k)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hy he).symm)

/-- The inverse weights reproduce every monic degree-N root polynomial,
without requiring interlacing for this algebraic identity. -/
theorem weightedDeletePolynomial_residueWeights {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (x : Tuple N) :
    weightedDeletePolynomial y (residueWeights y x) = rootPolynomial x := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hy
  · intro j
    rw [weightedDeletePolynomial_eval_entry, residueWeights,
      div_mul_cancel₀ _ (delete_product_ne_zero y hy j)]
  · rw [Fintype.card_fin, rootPolynomial_natDegree]
    exact lt_of_le_of_lt (max_le (weightedDeletePolynomial_natDegree_le y _) le_rfl) (Nat.lt_succ_self N)

theorem residueWeights_sum {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (x : Tuple N) : ∑ j, residueWeights y x j = 1 := by
  have he := congrArg (fun p : ℝ[X] => p.coeff N) (weightedDeletePolynomial_residueWeights y hy x)
  rw [weightedDeletePolynomial_coeff] at he
  exact he.trans (by simpa only [rootPolynomial_natDegree] using (rootPolynomial_monic x).coeff_natDegree)

/-- The residue formula recovers even boundary weights, including zero weights. -/
theorem residueWeights_interlacingRoots {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (d : Weights N) :
    residueWeights y (interlacingRoots y d) = d.val := by
  funext j
  unfold residueWeights
  rw [← (interlacingRoots_spec y d).2, weightedDeletePolynomial_eval_entry,
    mul_div_cancel_right₀ _ (delete_product_ne_zero y hy j)]

theorem continuous_residueWeights {N : ℕ} (y : Tuple (N + 1)) :
    Continuous (residueWeights y) := by
  apply continuous_pi
  intro j
  exact (continuous_root_eval N (y.x j)).div_const _

/-- For simple top rows, two different simplex weights cannot yield the same
ordered root tuple. No strict positivity condition is needed. -/
theorem interlacingRoots_injective {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) : Function.Injective (interlacingRoots y) := by
  intro d e he
  apply Subtype.ext
  rw [← residueWeights_interlacingRoots y hy d, ← residueWeights_interlacingRoots y hy e, he]

end OV.Orbital
