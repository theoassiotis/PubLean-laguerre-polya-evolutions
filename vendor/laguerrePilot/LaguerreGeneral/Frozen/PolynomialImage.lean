module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.PolynomialImage

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

theorem dixonAnderson_symmetricPolynomial_image
    (n : ℕ) (hn : 0 < n) (β θ : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    : ∃ q : MvPolynomial (Fin (n + 1)) ℝ,
      q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ x : Fin (n + 1) → ℝ, StrictMono x →
          dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x =
            MvPolynomial.eval x q := by
  exact LaguerreGeneral.Internal.dixonAnderson_symmetricPolynomial_image n hn β θ hβ hθ p hp

end LaguerreGeneral
