module

public import LaguerreEvolution.Internal.LaguerreSourceMarkovKernel
public import LaguerreEvolution.Internal.LaguerreKernelSemigroup
import Mathlib.Tactic

/-! Chapman–Kolmogorov for the actual source-selected unbounded Laguerre
transition kernel. Every integrability and moment input is produced. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LaguerreGeneral.Internal
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma laguerreSourceTransitionKernel_semigroup (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (s t : ℝ≥0) :
    laguerreSourceTransitionKernel D d θ hd hθ (s+t) =
      laguerreSourceTransitionKernel D d θ hd hθ t ∘ₖ
        laguerreSourceTransitionKernel D d θ hd hθ s :=
  nonnegative_polynomial_moment_kernel_semigroup n
    (fun k => laguerreDegreeLinearMap n k d θ)
    (laguerreSourceTransitionKernel D d θ hd hθ)
    (laguerreSourceTransitionKernel_polynomial_integrable D d θ hd hθ)
    (laguerreSourceTransitionKernel_moment D d θ hd hθ)
    (laguerreSourceTransitionKernel_exponential_integrable D d θ hd hθ) s t

end LaguerreGeneral.Internal
