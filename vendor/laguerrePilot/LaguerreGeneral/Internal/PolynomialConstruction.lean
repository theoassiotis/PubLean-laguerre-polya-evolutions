module

public import LaguerreGeneral.Internal.RootPolynomialLift
import Mathlib.Tactic

public section

open scoped BigOperators
open MeasureTheory

namespace LaguerreGeneral.Internal

/-- The constructed polynomial is the actual source link on elementary coordinates. -/
lemma link_eq_eval_coefficientExpectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (r : MvPolynomial (Fin n) ℝ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (elementarySubstitution n r)) x =
      MvPolynomial.eval x (coefficientExpectation n θ hθ (rootPolynomialLift n r)) := by
  rw [eval_coefficientExpectation]
  change (∫ y, MvPolynomial.eval y (elementarySubstitution n r)
      ∂dixonAndersonMeasureExpr n θ x) =
    ∫ u, MvPolynomial.eval (simplexWeights n u)
      (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (rootPolynomialLift n r))
      ∂simplexMeasureExpr n θ
  have hg : Continuous (fun u : Fin n → ℝ => MvPolynomial.eval (simplexWeights n u)
      (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (rootPolynomialLift n r))) :=
    (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (rootPolynomialLift n r)).continuous_eval.comp
      (continuous_pi (continuous_simplexWeights n))
  rw [← dixonAnderson_map_residueChart n θ x hx,
    integral_map (f := fun u : Fin n → ℝ => MvPolynomial.eval (simplexWeights n u)
      (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (rootPolynomialLift n r)))
      (continuous_residueChart n x).measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [simplexWeights_residueChart n x hx y, eval_specialize_upper,
      eval₂_rootPolynomialLift_residue n r x hx y])



lemma exists_polynomial_link_image_degree_bound (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin (n + 1)) ℝ, q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin (n + 1) → ℝ, StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q := by
  obtain ⟨r, hr, hdegree⟩ := exists_elementary_coordinates n p hp
  refine ⟨coefficientExpectation n θ hθ (rootPolynomialLift n r), ?_, ?_⟩
  · exact (coefficientExpectation_totalDegree_le n θ hθ _).trans
      ((rootPolynomialLift_totalDegree_le n r).trans hdegree)
  · intro x hx
    rw [← hr]
    exact link_eq_eval_coefficientExpectation n θ hθ r x hx

end LaguerreGeneral.Internal
