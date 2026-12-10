module

public import LaguerreGeneral.Internal.PolynomialSymmetry

public section

open MeasureTheory

namespace LaguerreGeneral.Internal

/-- The actual source link preserves symmetric polynomials and does not raise
total degree, on the full signed strict chamber for every positive shape. -/
lemma dixonAnderson_symmetricPolynomial_image_of_pos
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin (n + 1)) ℝ,
      q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ x : Fin (n + 1) → ℝ, StrictMono x →
          dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x =
            MvPolynomial.eval x q := by
  obtain ⟨r, hr, hdegree⟩ := exists_elementary_coordinates n p hp
  refine ⟨coefficientExpectation n θ hθ (rootPolynomialLift n r),
    coefficientExpectation_rootPolynomialLift_isSymmetric n θ hθ r, ?_, ?_⟩
  · exact (coefficientExpectation_totalDegree_le n θ hθ _).trans
      ((rootPolynomialLift_totalDegree_le n r).trans hdegree)
  · intro x hx
    rw [← hr]
    exact link_eq_eval_coefficientExpectation n θ hθ r x hx

set_option linter.unusedVariables false in
 
theorem dixonAnderson_symmetricPolynomial_image
    (n : ℕ) (hn : 0 < n) (β θ : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    : ∃ q : MvPolynomial (Fin (n + 1)) ℝ,
      q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ x : Fin (n + 1) → ℝ, StrictMono x →
          dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x =
            MvPolynomial.eval x q := by
  have hθpos : 0 < θ := by linarith only [hβ, hθ]
  exact dixonAnderson_symmetricPolynomial_image_of_pos n θ hθpos p hp

end LaguerreGeneral.Internal
