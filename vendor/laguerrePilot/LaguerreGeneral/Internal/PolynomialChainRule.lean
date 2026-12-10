module

public import LaguerreGeneral.Internal.PolynomialCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Formal first chain rule for finite polynomial substitutions, including polynomial coefficient rings. -/
lemma pderiv_eval₂_substitution (n m : ℕ) (R : Type*) [CommRing R]
    (f : ℝ →+* R) (A : Fin n → MvPolynomial (Fin m) R)
    (p : MvPolynomial (Fin n) ℝ) (j : Fin m) :
    MvPolynomial.pderiv j (MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) A p) =
      ∑ k : Fin n, MvPolynomial.pderiv j (A k) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) A (MvPolynomial.pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.pderiv_C,
      map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    have hdelta (k : Fin n) :
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) A
          (Pi.single (M := fun _ : Fin n => MvPolynomial (Fin n) ℝ) k 1 i) = if i = k then 1 else 0 := by
      by_cases h : i = k
      · subst k
        simp only [Pi.single_eq_same, map_one, ite_true]
      · simp only [Pi.single_eq_of_ne h, map_zero, h, ite_false]
    simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.pderiv_X, hdelta, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hp, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      ring
    · ring

/-- Formal mixed second chain rule, with both first and second substitution derivatives retained. -/
lemma pderiv_pderiv_eval₂_substitution (n m : ℕ) (R : Type*) [CommRing R]
    (f : ℝ →+* R) (A : Fin n → MvPolynomial (Fin m) R)
    (p : MvPolynomial (Fin n) ℝ) (i j : Fin m) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) A p)) =
      (∑ k : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv j (A k)) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) A (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (MvPolynomial.pderiv j (A k) * MvPolynomial.pderiv i (A l)) *
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) A
            (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  rw [pderiv_eval₂_substitution]
  simp only [map_sum, MvPolynomial.pderiv_mul, pderiv_eval₂_substitution,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma eval_eval₂_substitution (n m : ℕ) (A : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) =
      MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) p := by
  change MvPolynomial.eval x (MvPolynomial.eval₂ (MvPolynomial.C.comp (RingHom.id ℝ)) A p) = _
  rw [MvPolynomial.eval_eval₂]
  have h : (MvPolynomial.eval x).comp (MvPolynomial.C.comp (RingHom.id ℝ)) = RingHom.id ℝ := by
    ext c
    simp only [RingHom.comp_apply, RingHom.id_apply, MvPolynomial.eval_C]
  rw [h]
  rfl

 
lemma partialExpr_polynomial_substitution (n m : ℕ) (A : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) (j : Fin m) :
    partialExpr m j (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) x =
      ∑ k : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (A k)) *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p) := by
  have heq : (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) =
      fun z => MvPolynomial.eval z (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) := by
    funext z
    exact (eval_eval₂_substitution n m A p z).symm
  rw [heq, partialExpr_polynomial_eval, pderiv_eval₂_substitution]
  simp only [map_sum, map_mul, eval_eval₂_substitution]

/-- Full mixed second chain rule for the actual ordinary coordinate derivatives. -/
lemma partialExpr_partialExpr_polynomial_substitution (n m : ℕ)
    (A : Fin n → MvPolynomial (Fin m) ℝ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin m → ℝ) (i j : Fin m) :
    partialExpr m i (partialExpr m j
        (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p)) x =
      (∑ k : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j (A k))) *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (MvPolynomial.eval x (MvPolynomial.pderiv j (A k)) *
          MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) *
            MvPolynomial.eval (fun k => MvPolynomial.eval x (A k))
              (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  have heq : (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) =
      fun z => MvPolynomial.eval z (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) := by
    funext z
    exact (eval_eval₂_substitution n m A p z).symm
  rw [heq, partialExpr_partialExpr_polynomial_eval, pderiv_pderiv_eval₂_substitution]
  simp only [map_sum, map_add, map_mul, eval_eval₂_substitution]

end LaguerreGeneral.Internal
