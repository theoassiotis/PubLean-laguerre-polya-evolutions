module

public import LaguerreEvolution.Internal.LaguerrePolynomialFlow
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

set_option linter.unusedVariables false in
theorem laguerre_polynomial_flow_intertwining
    (n : ℕ) (hn : 0 < n) (β θ d : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (hd : 2 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    : ∃! FG : (ℝ → MvPolynomial (Fin n) ℝ) × (ℝ → MvPolynomial (Fin (n + 1)) ℝ),
      FG.1 0 = p ∧
      (∀ t : ℝ, (FG.1 t).IsSymmetric ∧ (FG.2 t).IsSymmetric ∧
        (FG.1 t).totalDegree ≤ p.totalDegree ∧ (FG.2 t).totalDegree ≤ p.totalDegree) ∧
      (∀ (t : ℝ) (y : Fin n → ℝ), Function.Injective y →
        HasDerivAt (fun s : ℝ => MvPolynomial.eval y (FG.1 s))
          (laguerreGeneratorExpr n d θ (fun z => MvPolynomial.eval z (FG.1 t)) y) t) ∧
      (∀ (t : ℝ) (x : Fin (n + 1) → ℝ), Function.Injective x →
        HasDerivAt (fun s : ℝ => MvPolynomial.eval x (FG.2 s))
          (laguerreGeneratorExpr (n + 1) (d - 2) θ (fun z => MvPolynomial.eval z (FG.2 t)) x) t) ∧
      ∀ (t : ℝ) (x : Fin (n + 1) → ℝ), StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (FG.1 t)) x =
          MvPolynomial.eval x (FG.2 t) := by
  have hθpos : 0 < θ := by linarith only [hβ, hθ]
  exact laguerre_polynomial_flow_intertwining_of_pos n θ hθpos d p hp

end LaguerreGeneral.Internal
