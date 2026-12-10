module

public import OV.Interlacing
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The deterministic polynomial in the Dixon–Anderson link

Assiotis–Najnudel 1905.08684v2, Definition 1.1. These algebraic prerequisites
allow coincident top-row entries and zero weights. The normalised weights yield
a monic degree-N polynomial. Reality and the ordered interlacing of its roots
are proved independently in `OV.OrbitalRoots`, not assumed in this definition.
-/

@[expose] public section

open Finset Polynomial

namespace OV
namespace Orbital

/-- The monic product with the j-th top-row entry deleted, retaining all other
indices and therefore retaining multiplicities of coincident entries. -/
noncomputable def deletePolynomial {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) : ℝ[X] :=
  ∏ k ∈ Finset.univ.erase j, (X - C (y.x k))

/-- The degree-N polynomial whose ordered roots will define the Dixon–Anderson link. -/
noncomputable def weightedDeletePolynomial {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ j, C (d j) * deletePolynomial y j

theorem deletePolynomial_monic {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).Monic := monic_prod_X_sub_C y.x _

theorem deletePolynomial_natDegree {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).natDegree = N := by
  classical
  unfold deletePolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (y.x k))]
  simp

theorem deletePolynomial_coeff {N : ℕ} (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).coeff N = 1 := by
  simpa only [deletePolynomial_natDegree y j] using (deletePolynomial_monic y j).coeff_natDegree

theorem weightedDeletePolynomial_natDegree_le {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) : (weightedDeletePolynomial y d).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (deletePolynomial_natDegree y j)

theorem weightedDeletePolynomial_coeff {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) : (weightedDeletePolynomial y d).coeff N = ∑ j, d j := by
  simp [weightedDeletePolynomial, Polynomial.coeff_C_mul, deletePolynomial_coeff]

theorem weightedDeletePolynomial_monic {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∑ j, d j = 1) :
    (weightedDeletePolynomial y d).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one N (weightedDeletePolynomial_natDegree_le y d)
    ((weightedDeletePolynomial_coeff y d).trans hd)

theorem weightedDeletePolynomial_natDegree {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∑ j, d j = 1) :
    (weightedDeletePolynomial y d).natDegree = N :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (weightedDeletePolynomial_natDegree_le y d)
    (by rw [weightedDeletePolynomial_coeff, hd]; exact one_ne_zero)

/-- Evaluation at a top-row coordinate leaves only the matching delete-one term.
The identity remains valid when top-row entries coincide. -/
theorem weightedDeletePolynomial_eval_entry {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    (weightedDeletePolynomial y d).eval (y.x j) =
      d j * ∏ k ∈ Finset.univ.erase j, (y.x j - y.x k) := by
  classical
  simp only [weightedDeletePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, deletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.sum_eq_single j
  · intro k _ hkj
    have hj : j ∈ (Finset.univ : Finset (Fin (N + 1))).erase k := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact Ne.symm hkj
    rw [Finset.prod_eq_zero hj (sub_self (y.x j)), mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

end Orbital
end OV
