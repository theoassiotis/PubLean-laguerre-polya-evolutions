module

public import LaguerreGeneral.Internal.ResidueSecondOrder
public import LaguerreGeneral.Internal.LiftedPolynomialIntegral
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

/-- Apply the full-weight second-order operator independently to each upper-variable coefficient. -/
noncomputable def coefficientDirichletSecondOrder (n : ℕ) (θ : ℝ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ) :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (dirichletSecondOrderPolynomial n θ (P.coeff d))

/-- Actual coefficient expectation annihilates every coefficientwise Dirichlet divergence. -/
lemma coefficientExpectation_secondOrder (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    coefficientExpectation n θ hθ (coefficientDirichletSecondOrder n θ P) = 0 := by
  unfold coefficientDirichletSecondOrder
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro d _
  rw [coefficientExpectation_monomial, simplexPolynomialExpectation_secondOrder,
    MvPolynomial.monomial_zero]

/-- General lifted polynomials have integrable evaluations under the actual source measure. -/
lemma integrable_liftedPolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    Integrable (fun y => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x P)
      (dixonAndersonMeasureExpr n θ x) := by
  apply (integrable_residuePolynomial n θ hθ x hx
    (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P)).congr
  exact Filter.Eventually.of_forall (fun y => eval_specialize_upper n P x (residueWeightExpr n x y))

/-- The coefficientwise second-order divergence has zero actual source integral. -/
lemma integral_liftedPolynomial_secondOrder (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    (∫ y, MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
      (coefficientDirichletSecondOrder n θ P) ∂dixonAndersonMeasureExpr n θ x) = 0 := by
  rw [integral_liftedPolynomial_eq_eval_expectation n θ hθ _ x hx,
    coefficientExpectation_secondOrder, map_zero]

end LaguerreGeneral.Internal
