module

public import OV.EnsembleConsistencyReduction
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Polynomial.Order

/-! # Neretin's reverse interlacing polynomial

For a fixed lower row x, positive residues xi and a real trace increment eta,
the larger row is the root tuple of (X-eta) P_x - sum_i xi_i P_x/(X-x_i).
The construction includes the empty lower row.
-/

@[expose] public section

open Polynomial Finset

namespace OV.Orbital

noncomputable def residuePolynomial {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) : ℝ[X] :=
  ∑ i, C (ξ i) * coordinateDeletePolynomial x.x i

noncomputable def borderedPolynomial {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) : ℝ[X] :=
  (X - C η) * rootPolynomial x - residuePolynomial x ξ

theorem residuePolynomial_natDegree_le {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) :
    (residuePolynomial x ξ).natDegree ≤ N - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (coordinateDeletePolynomial_natDegree x.x i)

theorem borderedPolynomial_isMonicOfDegree {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) :
    (borderedPolynomial x ξ η).IsMonicOfDegree (N + 1) := by
  apply Polynomial.IsMonicOfDegree.sub
  · have hp : (rootPolynomial x).IsMonicOfDegree N :=
      ⟨rootPolynomial_natDegree x, rootPolynomial_monic x⟩
    simpa only [Nat.add_comm] using (Polynomial.isMonicOfDegree_X_sub_one η).mul hp
  · exact lt_of_le_of_lt (residuePolynomial_natDegree_le x ξ) (by omega)

theorem residuePolynomial_eval_entry {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (i : Fin N) :
    (residuePolynomial x ξ).eval (x.x i) = ξ i * ∏ k ∈ univ.erase i, (x.x i - x.x k) := by
  classical
  simp only [residuePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    coordinateDeletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hi : i ∈ (univ : Finset (Fin N)).erase j := by simp [hji.symm]
    rw [Finset.prod_eq_zero hi (sub_self (x.x i)), mul_zero]
  · simp

theorem rootPolynomial_eval_entry {N : ℕ} (x : Tuple N) (i : Fin N) :
    (rootPolynomial x).eval (x.x i) = 0 := by
  rw [rootPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem borderedPolynomial_eval_entry {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) (i : Fin N) :
    (borderedPolynomial x ξ η).eval (x.x i) = -ξ i * ∏ k ∈ univ.erase i, (x.x i - x.x k) := by
  simp only [borderedPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, rootPolynomial_eval_entry,
    residuePolynomial_eval_entry, mul_zero, zero_sub]
  ring

/-- The coefficient immediately below the leading term is the negative total
trace; residue perturbations have strictly smaller degree. -/
theorem borderedPolynomial_coeff_trace {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) :
    (borderedPolynomial x ξ η).coeff N = -(η + ∑ i, x.x i) := by
  cases N with
  | zero => simp [borderedPolynomial, residuePolynomial, rootPolynomial]
  | succ N =>
    have hz : (residuePolynomial x ξ).coeff (N + 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (residuePolynomial_natDegree_le x ξ) (by omega)
    have hp : (rootPolynomial x).coeff (N + 1) = 1 := by
      simpa only [rootPolynomial_natDegree] using (rootPolynomial_monic x).coeff_natDegree
    have hn : (rootPolynomial x).coeff N = -∑ i, x.x i := by
      have h := Polynomial.prod_X_sub_C_coeff_card_pred univ x.x (by simp)
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, rootPolynomial] using h
    rw [borderedPolynomial, Polynomial.coeff_sub, hz, sub_zero, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hp, hn]
    ring

end OV.Orbital
