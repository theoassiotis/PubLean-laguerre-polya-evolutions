module

public import LaguerreGeneral.Internal.PolynomialConstruction
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

public section

open scoped BigOperators
open MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

lemma simplexPolynomialExpectation_rename (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (e : Equiv.Perm (Fin (n + 1))) :
    simplexPolynomialExpectation n θ hθ (MvPolynomial.rename e p) =
      simplexPolynomialExpectation n θ hθ p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [simplexPolynomialExpectation_monomial]
    change (∫ u, MvPolynomial.eval (simplexWeights n u) (MvPolynomial.rename e (MvPolynomial.monomial d c))
      ∂simplexMeasureExpr n θ) = _
    have heq : (fun u => MvPolynomial.eval (simplexWeights n u)
        (MvPolynomial.rename e (MvPolynomial.monomial d c))) =
        fun u => c * simplexMonomial n (d ∘ e.symm) u := by
      funext u
      rw [MvPolynomial.eval_rename, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
      change c * (∏ j, simplexWeights n u (e j) ^ d j) =
        c * ∏ j, simplexWeights n u j ^ d (e.symm j)
      congr 1
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.prod_comp e (fun j => simplexWeights n u j ^ d (e.symm j)))
    rw [heq, integral_const_mul, integral_simplexMonomial n θ hθ (d ∘ e.symm),
      dirichletMomentExpr_perm]
  | add p q hp hq => simp only [map_add, hp, hq]

lemma nodal_erase_comp_perm (n : ℕ) (x : Fin (n + 1) → ℝ)
    (e : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Lagrange.nodal (Finset.univ.erase j) (x ∘ e) =
      Lagrange.nodal (Finset.univ.erase (e j)) x := by
  unfold Lagrange.nodal
  apply Finset.prod_bij (fun i _ => e i)
  · intro i hi
    exact Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩
  · intro i _ k _ hik
    exact e.injective hik
  · intro t ht
    refine ⟨e.symm t, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply t⟩
    intro heq
    exact (Finset.mem_erase.mp ht).1 (by simpa only [Equiv.apply_symm_apply] using congrArg e heq)
  · intro i _
    rfl

lemma omittedElementary_comp_perm (n k : ℕ) (hk : k ≤ n) (x : Fin (n + 1) → ℝ)
    (e : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    omittedElementary n k (x ∘ e) j = omittedElementary n k x (e j) := by
  have hformula (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
      (Lagrange.nodal (Finset.univ.erase i) z).coeff (n - k) =
        (-1 : ℝ) ^ k * omittedElementary n k z i := by
    have hcard : (Finset.univ.erase i).card = n := by
      simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel]
    simpa only [hcard, omittedElementary] using nodal_coeff_card_sub (Finset.univ.erase i) z k
      (by simpa only [hcard] using hk)
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff (n - k)) (nodal_erase_comp_perm n x e j)
  rw [hformula, hformula] at hc
  exact mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))) hc

lemma eval₂_weightedElementaryPolynomial_perm (n k : ℕ) (hk : k ≤ n)
    (x w : Fin (n + 1) → ℝ) (e : Equiv.Perm (Fin (n + 1))) :
    MvPolynomial.eval₂ (MvPolynomial.eval w) (x ∘ e) (weightedElementaryPolynomial n k) =
      MvPolynomial.eval₂ (MvPolynomial.eval (w ∘ e.symm)) x (weightedElementaryPolynomial n k) := by
  rw [eval₂_weightedElementaryPolynomial, eval₂_weightedElementaryPolynomial]
  simp_rw [omittedElementary_comp_perm n k hk x e]
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun j => w (e.symm j) * omittedElementary n k x j))

lemma eval₂_rootPolynomialLift_perm (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x w : Fin (n + 1) → ℝ) (e : Equiv.Perm (Fin (n + 1))) :
    MvPolynomial.eval₂ (MvPolynomial.eval w) (x ∘ e) (rootPolynomialLift n r) =
      MvPolynomial.eval₂ (MvPolynomial.eval (w ∘ e.symm)) x (rootPolynomialLift n r) := by
  have hhom : (MvPolynomial.eval₂Hom (MvPolynomial.eval w) (x ∘ e)).comp
      (rootPolynomialLift n).toRingHom =
      (MvPolynomial.eval₂Hom (MvPolynomial.eval (w ∘ e.symm)) x).comp
        (rootPolynomialLift n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval₂ (MvPolynomial.eval w) (x ∘ e) (rootPolynomialLift n (MvPolynomial.C c)) =
        MvPolynomial.eval₂ (MvPolynomial.eval (w ∘ e.symm)) x (rootPolynomialLift n (MvPolynomial.C c))
      simp only [MvPolynomial.algHom_C, MvPolynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    · intro i
      change MvPolynomial.eval₂ (MvPolynomial.eval w) (x ∘ e) (rootPolynomialLift n (MvPolynomial.X i)) =
        MvPolynomial.eval₂ (MvPolynomial.eval (w ∘ e.symm)) x (rootPolynomialLift n (MvPolynomial.X i))
      simp only [rootPolynomialLift, MvPolynomial.aeval_X]
      exact eval₂_weightedElementaryPolynomial_perm n (i.val + 1) (Nat.succ_le_of_lt i.isLt) x w e
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →+* ℝ => f r) hhom

lemma specialize_rootPolynomialLift_perm (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) (e : Equiv.Perm (Fin (n + 1))) :
    MvPolynomial.eval (fun i => MvPolynomial.C ((x ∘ e) i)) (rootPolynomialLift n r) =
      MvPolynomial.rename e.symm (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (rootPolynomialLift n r)) := by
  apply MvPolynomial.funext
  intro w
  simp only [MvPolynomial.eval_rename, eval_specialize_upper]
  exact eval₂_rootPolynomialLift_perm n r x w e

/-- The coefficientwise expectation is symmetric in every upper coordinate. -/
lemma coefficientExpectation_rootPolynomialLift_isSymmetric (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (r : MvPolynomial (Fin n) ℝ) :
    (coefficientExpectation n θ hθ (rootPolynomialLift n r)).IsSymmetric := by
  intro e
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_rename, eval_coefficientExpectation, eval_coefficientExpectation,
    specialize_rootPolynomialLift_perm, simplexPolynomialExpectation_rename]

end LaguerreGeneral.Internal
