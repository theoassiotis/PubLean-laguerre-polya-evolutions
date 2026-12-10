module

public import LaguerreGeneral.Internal.PolynomialExpectation
public import LaguerreGeneral.Internal.ResidueLaw
import Mathlib.Tactic

public section

open MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

/-- The actual source integral of any lifted weight polynomial equals evaluation
of its coefficientwise Dirichlet expectation. -/
lemma integral_liftedPolynomial_eq_eval_expectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ))
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    (∫ y, MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x P
      ∂dixonAndersonMeasureExpr n θ x) = MvPolynomial.eval x (coefficientExpectation n θ hθ P) := by
  rw [eval_coefficientExpectation]
  change _ = ∫ u, MvPolynomial.eval (simplexWeights n u)
    (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P) ∂simplexMeasureExpr n θ
  have hg : Continuous (fun u : Fin n → ℝ => MvPolynomial.eval (simplexWeights n u)
      (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P)) :=
    (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P).continuous_eval.comp
      (continuous_pi (continuous_simplexWeights n))
  rw [← dixonAnderson_map_residueChart n θ x hx,
    integral_map (f := fun u : Fin n → ℝ => MvPolynomial.eval (simplexWeights n u)
      (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P))
      (continuous_residueChart n x).measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [simplexWeights_residueChart n x hx y, eval_specialize_upper])

end LaguerreGeneral.Internal
