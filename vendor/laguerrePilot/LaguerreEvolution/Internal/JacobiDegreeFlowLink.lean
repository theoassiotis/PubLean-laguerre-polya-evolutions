module

public import LaguerreEvolution.Internal.PolynomialLinearFlow
public import LaguerreGeneral.Internal.DegreeMapIntertwining
import Mathlib.Tactic

/-! The already proved source generator intertwiner transported through the
existing finite-degree polynomial flows. No stochastic law is chosen here. -/

public section

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma degreeLinearFlow_map_intertwining (n m k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k))
    (B : Module.End ℝ (symmetricDegreeSubmodule m k))
    (L : symmetricDegreeSubmodule n k →ₗ[ℝ] symmetricDegreeSubmodule m k)
    (hcomm : B.comp L = L.comp A) (p : symmetricDegreeSubmodule n k) (t : ℝ) :
    L (degreeLinearFlow n k A p t) = degreeLinearFlow m k B (L p) t := by
  have h := degreeLinearFlow_unique m k B (L p) (fun s => L (degreeLinearFlow n k A p s))
    (by rw [degreeLinearFlow_zero]) (fun s x _ => by
      have hd := hasDerivAt_degreeLinearFlow_form n k A p ((degreeEvaluation m k x).comp L) s
      have he := congrArg (fun C => C (degreeLinearFlow n k A p s)) hcomm
      simp only [LinearMap.comp_apply] at he hd
      rw [he]
      exact hd)
  exact congrFun h t

lemma jacobi_degree_flow_link (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (p : symmetricDegreeSubmodule n k) (t : ℝ) :
    linkDegreeLinearMap n k θ hθ (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p t) =
      degreeLinearFlow (n + 1) k (jacobiDegreeLinearMap (n + 1) k (a - 1) (b - 1) θ)
        (linkDegreeLinearMap n k θ hθ p) t :=
  degreeLinearFlow_map_intertwining n (n + 1) k _ _ _
    (jacobiDegreeLinearMap_intertwining n k θ hθ a b) p t

end LaguerreGeneral.Internal
