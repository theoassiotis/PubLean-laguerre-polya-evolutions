module

public import LaguerreEvolution.Internal.JacobiDegreeFlowLink
import Mathlib.Tactic

/-! The frozen Laguerre generator intertwiner transported through actual degree flows. -/
public section
namespace LaguerreGeneral.Internal

lemma laguerre_degree_flow_link (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : ℝ)
    (p : symmetricDegreeSubmodule n k) (t : ℝ) :
    linkDegreeLinearMap n k θ hθ (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p t) =
      degreeLinearFlow (n+1) k (laguerreDegreeLinearMap (n+1) k (d-2) θ)
        (linkDegreeLinearMap n k θ hθ p) t :=
  degreeLinearFlow_map_intertwining n (n+1) k _ _ _
    (laguerreDegreeLinearMap_intertwining n k θ hθ d) p t

end LaguerreGeneral.Internal
