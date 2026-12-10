module

public import LaguerreGeneral.Internal.DirichletSecondOrder
public import LaguerreGeneral.Internal.ResidueLaw
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

/-- Every polynomial in all actual residue weights is genuinely integrable. -/
lemma integrable_residuePolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    Integrable (fun y => MvPolynomial.eval (residueWeightExpr n x y) P)
      (dixonAndersonMeasureExpr n θ x) := by
  have hi := integrable_simplexPolynomial n θ hθ P
  rw [← dixonAnderson_map_residueChart n θ x hx] at hi
  have hc := hi.comp_aemeasurable (continuous_residueChart n x).measurable.aemeasurable
  have heq : (fun u => MvPolynomial.eval (simplexWeights n u) P) ∘ residueChart n x =
      fun y => MvPolynomial.eval (residueWeightExpr n x y) P := by
    funext y
    simp only [Function.comp_apply, simplexWeights_residueChart n x hx y]
  rwa [heq] at hc

/-- Polynomial expectations of full residue weights are the actual Dirichlet expectations. -/
lemma integral_residuePolynomial_eq_expectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    (∫ y, MvPolynomial.eval (residueWeightExpr n x y) P ∂dixonAndersonMeasureExpr n θ x) =
      simplexPolynomialExpectation n θ hθ P := by
  change _ = ∫ u, MvPolynomial.eval (simplexWeights n u) P ∂simplexMeasureExpr n θ
  have hc : Continuous (fun u : Fin n → ℝ => MvPolynomial.eval (simplexWeights n u) P) :=
    P.continuous_eval.comp (continuous_pi (continuous_simplexWeights n))
  rw [← dixonAnderson_map_residueChart n θ x hx,
    integral_map (continuous_residueChart n x).measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [simplexWeights_residueChart n x hx y])

/-- The pairwise Stein expression integrates to zero under the unchanged source kernel. -/
lemma integral_residuePolynomial_pairStein (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (i j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    (∫ y, MvPolynomial.eval (residueWeightExpr n x y)
      (dirichletPairSteinPolynomial n θ i j P) ∂dixonAndersonMeasureExpr n θ x) = 0 := by
  rw [integral_residuePolynomial_eq_expectation n θ hθ x hx, simplexPolynomialExpectation_pairStein]

lemma integral_residuePolynomial_secondOrder (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    (∫ y, MvPolynomial.eval (residueWeightExpr n x y)
      (dirichletSecondOrderPolynomial n θ P) ∂dixonAndersonMeasureExpr n θ x) = 0 := by
  rw [integral_residuePolynomial_eq_expectation n θ hθ x hx, simplexPolynomialExpectation_secondOrder]

/-- A second-order integration-by-parts identity for two full-weight test polynomials. -/
lemma integral_residuePolynomial_secondOrder_energy (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    (∫ y, MvPolynomial.eval (residueWeightExpr n x y)
        (P * dirichletSecondOrderPolynomial n θ Q) ∂dixonAndersonMeasureExpr n θ x) =
      -(2 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∫ y, MvPolynomial.eval (residueWeightExpr n x y)
          (MvPolynomial.X i * MvPolynomial.X j *
            (weightPairDerivative n i j P * weightPairDerivative n i j Q))
          ∂dixonAndersonMeasureExpr n θ x := by
  simp_rw [integral_residuePolynomial_eq_expectation n θ hθ x hx]
  exact simplexPolynomialExpectation_secondOrder_energy n θ hθ P Q

lemma integral_residuePolynomial_secondOrder_symmetric (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    (∫ y, MvPolynomial.eval (residueWeightExpr n x y)
        (P * dirichletSecondOrderPolynomial n θ Q) ∂dixonAndersonMeasureExpr n θ x) =
      ∫ y, MvPolynomial.eval (residueWeightExpr n x y)
        (Q * dirichletSecondOrderPolynomial n θ P) ∂dixonAndersonMeasureExpr n θ x := by
  simp_rw [integral_residuePolynomial_eq_expectation n θ hθ x hx]
  exact simplexPolynomialExpectation_secondOrder_symmetric n θ hθ P Q

lemma integral_residuePolynomial_secondOrder_nonpos (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    (∫ y, MvPolynomial.eval (residueWeightExpr n x y)
      (P * dirichletSecondOrderPolynomial n θ P) ∂dixonAndersonMeasureExpr n θ x) ≤ 0 := by
  rw [integral_residuePolynomial_eq_expectation n θ hθ x hx]
  exact simplexPolynomialExpectation_secondOrder_nonpos n θ hθ P

end LaguerreGeneral.Internal
