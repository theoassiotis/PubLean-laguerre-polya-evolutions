module

public import LaguerreEvolution.Internal.JacobiSourceTransitionFamily
public import LaguerreEvolution.Internal.JacobiKernelSemigroup
import Mathlib.Tactic

/-! Actual source-associated Jacobi transition kernels, with no assumed moments. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BoundedContinuousFunction
namespace LaguerreGeneral.Internal
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def jacobiSourceTransitionKernel (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) : Kernel (orderedUnitCube n) (orderedUnitCube n) :=
  orderedCubeProbabilityKernel (jacobiSourceTransitionFamily D a b θ ha hb hθ T)
    ((continuous_jacobiSourceTransitionFamily D a b θ ha hb hθ).comp
      (continuous_const.prodMk continuous_id))

instance jacobiSourceTransitionKernel_isMarkov (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    IsMarkovKernel (jacobiSourceTransitionKernel D a b θ ha hb hθ T) := by
  unfold jacobiSourceTransitionKernel
  infer_instance

lemma jacobiSourceTransitionKernel_moment (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val ∂jacobiSourceTransitionKernel D a b θ ha hb hθ T x) =
      MvPolynomial.eval x.val (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val :=
  jacobiSourceTransitionFamily_moment D a b θ ha hb hθ T x k p

lemma jacobiSourceTransitionKernel_source_law (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {E : JacobiSourceBrownianBasis n Ξ Q} (S : JacobiSourceSolution E a b θ x) :
    (jacobiSourceTransitionKernel D a b θ ha hb hθ T x).map Subtype.val = Q.map (S.Y T) := by
  change (jacobiSourceTransitionFamily D a b θ ha hb hθ T x : Measure (orderedUnitCube n)).map Subtype.val = _
  rw [jacobiSourceTransitionFamily_eq_law D a b θ ha hb hθ T x S]
  exact S.law_map T

lemma jacobiSourceTransitionKernel_zero (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) :
    jacobiSourceTransitionKernel D a b θ ha hb hθ 0 = Kernel.id :=
  jacobi_polynomial_moment_kernel_zero n a b θ _ _
    (jacobiSourceTransitionFamily_moment D a b θ ha hb hθ)

lemma jacobiSourceTransitionKernel_semigroup (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (s t : ℝ≥0) :
    jacobiSourceTransitionKernel D a b θ ha hb hθ (s+t) =
      jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₖ jacobiSourceTransitionKernel D a b θ ha hb hθ s :=
  jacobi_polynomial_moment_kernel_semigroup n a b θ _ _
    (jacobiSourceTransitionFamily_moment D a b θ ha hb hθ) s t

lemma continuous_jacobiSourceTransitionKernel_integral (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (f : orderedUnitCube n →ᵇ ℝ) :
    Continuous (fun z : ℝ≥0 × orderedUnitCube n =>
      ∫ y, f y ∂jacobiSourceTransitionKernel D a b θ ha hb hθ z.1 z.2) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_jacobiSourceTransitionFamily D a b θ ha hb hθ)

end LaguerreGeneral.Internal
