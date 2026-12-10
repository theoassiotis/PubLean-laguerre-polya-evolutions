module

public import LaguerreEvolution.Internal.LinkedPolynomialFlow
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

lemma laguerre_polynomial_flow_intertwining_of_pos
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : ℝ)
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
  have hA (q : symmetricDegreeSubmodule n p.totalDegree) (y : Fin n → ℝ) (hy : Function.Injective y) :
      laguerreGeneratorExpr n d θ (fun z => MvPolynomial.eval z q.val) y =
        MvPolynomial.eval y (laguerreDegreeLinearMap n p.totalDegree d θ q).val := by
    exact (laguerrePolynomialRepresentative_spec n d θ q.val
      ((mem_symmetricDegreeSubmodule n p.totalDegree q.val).mp q.property).1).2.2 y hy
  have hB (q : symmetricDegreeSubmodule (n + 1) p.totalDegree) (x : Fin (n + 1) → ℝ)
      (hx : Function.Injective x) :
      laguerreGeneratorExpr (n + 1) (d - 2) θ (fun z => MvPolynomial.eval z q.val) x =
        MvPolynomial.eval x (laguerreDegreeLinearMap (n + 1) p.totalDegree (d - 2) θ q).val := by
    exact (laguerrePolynomialRepresentative_spec (n + 1) (d - 2) θ q.val
      ((mem_symmetricDegreeSubmodule (n + 1) p.totalDegree q.val).mp q.property).1).2.2 x hx
  exact exists_unique_linked_polynomial_flow n p.totalDegree θ hθ
    (laguerreDegreeLinearMap n p.totalDegree d θ)
    (laguerreDegreeLinearMap (n + 1) p.totalDegree (d - 2) θ)
    (fun q y => laguerreGeneratorExpr n d θ (fun z => MvPolynomial.eval z q) y)
    (fun q x => laguerreGeneratorExpr (n + 1) (d - 2) θ (fun z => MvPolynomial.eval z q) x)
    hA hB (laguerreDegreeLinearMap_intertwining n p.totalDegree θ hθ d)
    ⟨p, (mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp, le_rfl⟩⟩

end LaguerreGeneral.Internal
