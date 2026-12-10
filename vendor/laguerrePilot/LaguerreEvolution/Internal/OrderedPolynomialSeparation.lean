module

public import LaguerreEvolution.Internal.CompactPolynomialMoments
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! Symmetric polynomials distinguish weakly ordered tuples, including ties.
The compact carrier below is the literal closed ordered unit cube. -/

@[expose] public section

open Set MvPolynomial

namespace LaguerreGeneral.Internal

/-- The closed ordered unit cube; equality of adjacent coordinates is allowed. -/
def orderedUnitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ x ∈ Icc (0 : Fin n → ℝ) 1}

lemma isClosed_orderedUnitCube (n : ℕ) : IsClosed (orderedUnitCube n) :=
  isClosed_monotone.inter isClosed_Icc

lemma isCompact_orderedUnitCube (n : ℕ) : IsCompact (orderedUnitCube n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_orderedUnitCube n) (fun _ hx => hx.2)

instance orderedUnitCube_compactSpace (n : ℕ) : CompactSpace (orderedUnitCube n) :=
  isCompact_iff_compactSpace.mp (isCompact_orderedUnitCube n)

lemma monotone_tuple_eq_of_esymm (n : ℕ) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y)
    (h : ∀ k : ℕ, MvPolynomial.eval x (esymm (Fin n) ℝ k) =
      MvPolynomial.eval y (esymm (Fin n) ℝ k)) : x = y := by
  have he : ∀ k : ℕ, (↑(List.ofFn x) : Multiset ℝ).esymm k =
      (↑(List.ofFn y) : Multiset ℝ).esymm k := by
    intro k
    rw [← Fin.univ_val_map, ← Fin.univ_val_map,
      ← aeval_esymm_eq_multiset_esymm (Fin n) ℝ k x,
      ← aeval_esymm_eq_multiset_esymm (Fin n) ℝ k y]
    exact h k
  have hp : ((↑(List.ofFn x) : Multiset ℝ).map
      (fun t => Polynomial.X - Polynomial.C t)).prod =
      ((↑(List.ofFn y) : Multiset ℝ).map
        (fun t => Polynomial.X - Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.coe_card, List.length_ofFn, he]
  have hm : (↑(List.ofFn x) : Multiset ℝ) = ↑(List.ofFn y) := by
    simpa only [Polynomial.roots_multiset_prod_X_sub_C] using
      congrArg Polynomial.roots hp
  apply List.ofFn_injective
  apply List.Perm.eq_of_sortedLE
  · exact List.sortedLE_iff_pairwise.mpr (List.pairwise_ofFn.mpr fun _ _ hij => hx hij.le)
  · exact List.sortedLE_iff_pairwise.mpr (List.pairwise_ofFn.mpr fun _ _ hij => hy hij.le)
  · exact Quotient.exact hm

lemma exists_symmetric_polynomial_separating_ordered (n : ℕ) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hne : x ≠ y) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric ∧
      MvPolynomial.eval x p ≠ MvPolynomial.eval y p := by
  classical
  have h : ¬ ∀ k : ℕ, MvPolynomial.eval x (esymm (Fin n) ℝ k) =
      MvPolynomial.eval y (esymm (Fin n) ℝ k) :=
    fun he => hne (monotone_tuple_eq_of_esymm n x y hx hy he)
  obtain ⟨k, hk⟩ := not_forall.mp h
  exact ⟨esymm (Fin n) ℝ k, esymm_isSymmetric (Fin n) ℝ k, hk⟩

end LaguerreGeneral.Internal
