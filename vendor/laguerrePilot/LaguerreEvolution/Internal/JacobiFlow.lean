module

public import LaguerreEvolution.Internal.JacobiPolynomialFlow
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

set_option linter.unusedVariables false in
theorem jacobi_polynomial_flow_intertwining
    (n : ℕ) (hn : 0 < n) (β θ a b : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    : ∃! FG : (ℝ → MvPolynomial (Fin n) ℝ) × (ℝ → MvPolynomial (Fin (n + 1)) ℝ),
      FG.1 0 = p ∧
      (∀ t : ℝ, (FG.1 t).IsSymmetric ∧ (FG.2 t).IsSymmetric ∧
        (FG.1 t).totalDegree ≤ p.totalDegree ∧ (FG.2 t).totalDegree ≤ p.totalDegree) ∧
      (∀ (t : ℝ) (y : Fin n → ℝ), Function.Injective y →
        HasDerivAt (fun s : ℝ => MvPolynomial.eval y (FG.1 s))
          (jacobiGeneratorExpr n a b θ (fun z => MvPolynomial.eval z (FG.1 t)) y) t) ∧
      (∀ (t : ℝ) (x : Fin (n + 1) → ℝ), Function.Injective x →
        HasDerivAt (fun s : ℝ => MvPolynomial.eval x (FG.2 s))
          (jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ (fun z => MvPolynomial.eval z (FG.2 t)) x) t) ∧
      ∀ (t : ℝ) (x : Fin (n + 1) → ℝ), StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (FG.1 t)) x =
          MvPolynomial.eval x (FG.2 t) := by
  have hθpos : 0 < θ := by linarith only [hβ, hθ]
  exact jacobi_polynomial_flow_intertwining_of_pos n θ hθpos a b p hp

end LaguerreGeneral.Internal
