module

public import LaguerreEvolution.Internal.OrderedCubeProbabilityKernel
import Mathlib.Tactic

/-! The already constructed weak-upper Dixon–Anderson law as a subtype kernel. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory
namespace LaguerreGeneral.Internal

noncomputable def dixonAndersonOrderedKernel (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Kernel (orderedUnitCube (n+1)) (orderedUnitCube n) :=
  orderedCubeProbabilityKernel (dixonAndersonBoundaryFamily n θ hθ)
    (continuous_dixonAndersonBoundaryFamily n θ hθ)

instance dixonAndersonOrderedKernel_isMarkov (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonOrderedKernel n θ hθ) := by
  unfold dixonAndersonOrderedKernel
  infer_instance

lemma dixonAndersonOrderedKernel_map (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n+1)) :
    (dixonAndersonOrderedKernel n θ hθ x).map Subtype.val = dixonAndersonBoundaryKernel n θ hθ x := rfl

lemma dixonAndersonOrderedKernel_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n+1)) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val ∂dixonAndersonOrderedKernel n θ hθ x) =
      MvPolynomial.eval x.val (linkDegreeLinearMap n k θ hθ p).val := by
  have hs := congrFun ((dixonAndersonBoundaryFamily_spec n θ hθ).2.1 x)
    ⟨p.val, ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1⟩
  exact hs

end LaguerreGeneral.Internal
