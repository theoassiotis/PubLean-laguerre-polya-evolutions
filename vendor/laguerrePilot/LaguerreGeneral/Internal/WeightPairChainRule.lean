module

public import LaguerreGeneral.Internal.PolynomialChainRule
public import LaguerreGeneral.Internal.DirichletSecondOrder
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma weightPairDerivative_sum (n m : ℕ) (i j : Fin (n + 1))
    (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) :
    weightPairDerivative n i j (∑ k : Fin m, P k) =
      ∑ k : Fin m, weightPairDerivative n i j (P k) := by
  simp only [weightPairDerivative, map_sum, Finset.sum_sub_distrib]

lemma weightPairDerivative_substitution (n m : ℕ) (i j : Fin (n + 1))
    (A : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (p : MvPolynomial (Fin m) ℝ) :
    weightPairDerivative n i j (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) =
      ∑ k : Fin m, weightPairDerivative n i j (A k) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A (MvPolynomial.pderiv k p) := by
  rw [weightPairDerivative, pderiv_eval₂_substitution, pderiv_eval₂_substitution,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [weightPairDerivative]
  ring

lemma secondWeightPairDerivative_substitution (n m : ℕ) (i j : Fin (n + 1))
    (A : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (p : MvPolynomial (Fin m) ℝ) :
    weightPairDerivative n i j (weightPairDerivative n i j
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p)) =
      (∑ k : Fin m, weightPairDerivative n i j (weightPairDerivative n i j (A k)) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A (MvPolynomial.pderiv k p)) +
      ∑ k : Fin m, ∑ l : Fin m,
        (weightPairDerivative n i j (A k) * weightPairDerivative n i j (A l)) *
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A
            (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  rw [weightPairDerivative_substitution, weightPairDerivative_sum]
  simp only [weightPairDerivative_mul, weightPairDerivative_substitution,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- The full Dirichlet pair operator obeys the substitution chain rule, retaining
both its coordinate drift and its quadratic tangent derivative term. -/
lemma dirichletPairSecondOrder_substitution (n m : ℕ) (θ : ℝ) (i j : Fin (n + 1))
    (A : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (p : MvPolynomial (Fin m) ℝ) :
    dirichletPairSecondOrderPolynomial n θ i j
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) =
      (∑ k : Fin m, dirichletPairSecondOrderPolynomial n θ i j (A k) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A (MvPolynomial.pderiv k p)) +
      MvPolynomial.X i * MvPolynomial.X j * ∑ k : Fin m, ∑ l : Fin m,
        (weightPairDerivative n i j (A k) * weightPairDerivative n i j (A l)) *
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A
            (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  have hsum :
      (∑ k : Fin m, dirichletPairSecondOrderPolynomial n θ i j (A k) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A (MvPolynomial.pderiv k p)) =
      MvPolynomial.X i * MvPolynomial.X j *
        (∑ k : Fin m, weightPairDerivative n i j (weightPairDerivative n i j (A k)) *
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A (MvPolynomial.pderiv k p)) -
      (MvPolynomial.C θ * (MvPolynomial.X i - MvPolynomial.X j)) *
        ∑ k : Fin m, weightPairDerivative n i j (A k) *
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A (MvPolynomial.pderiv k p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [dirichletPairSecondOrderPolynomial]
    ring
  rw [dirichletPairSecondOrderPolynomial, secondWeightPairDerivative_substitution,
    weightPairDerivative_substitution, hsum]
  ring


lemma eval_dirichletPairSecondOrder_substitution (n m : ℕ) (θ : ℝ) (i j : Fin (n + 1))
    (A : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (p : MvPolynomial (Fin m) ℝ)
    (w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ i j
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p)) =
      (∑ k : Fin m, MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ i j (A k)) *
        MvPolynomial.eval (fun k => MvPolynomial.eval w (A k)) (MvPolynomial.pderiv k p)) +
      w i * w j * ∑ k : Fin m, ∑ l : Fin m,
        (MvPolynomial.eval w (weightPairDerivative n i j (A k)) *
          MvPolynomial.eval w (weightPairDerivative n i j (A l))) *
          MvPolynomial.eval (fun k => MvPolynomial.eval w (A k))
            (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  rw [dirichletPairSecondOrder_substitution]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_X, eval_eval₂_substitution]

end LaguerreGeneral.Internal
