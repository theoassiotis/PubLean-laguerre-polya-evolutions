module

public import LaguerreEvolution.Internal.FaithfulFilteredBrownianBasis
public import LaguerreEvolution.Internal.LaguerreSourceKernelIntertwining
public import LaguerreEvolution.Internal.JacobiSourceKernelIntertwining
import Mathlib.Tactic

/-! Actual source solutions and both Theorem 1.1 kernel identities on the
constructed Brownian spaces, with no supplied probability or Brownian basis. -/
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LaguerreGeneral.Internal

theorem nonempty_canonical_laguerreSourceSolution (n : ℕ)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedNonnegativeChamber n) :
    Nonempty (LaguerreSourceSolution (faithfulFilteredBrownianBasis n) d θ x) :=
  nonempty_laguerreSourceSolution (faithfulFilteredBrownianBasis n) d θ hd hθ x

theorem nonempty_canonical_jacobiSourceSolution (n : ℕ)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    Nonempty (JacobiSourceSolution (faithfulFilteredBrownianBasis n) a b θ x) :=
  nonempty_jacobiSourceSolution (faithfulFilteredBrownianBasis n) a b θ ha hb hθ x

noncomputable def canonicalLaguerreTransitionKernel (n : ℕ)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n) :=
  laguerreSourceTransitionKernel (faithfulFilteredBrownianBasis n) d θ hd hθ T

noncomputable def canonicalJacobiTransitionKernel (n : ℕ)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    Kernel (orderedUnitCube n) (orderedUnitCube n) :=
  jacobiSourceTransitionKernel (faithfulFilteredBrownianBasis n) a b θ ha hb hθ T

instance canonicalLaguerreTransitionKernel_isMarkov (n : ℕ)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    IsMarkovKernel (canonicalLaguerreTransitionKernel n d θ hd hθ T) := by
  unfold canonicalLaguerreTransitionKernel
  infer_instance

instance canonicalJacobiTransitionKernel_isMarkov (n : ℕ)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    IsMarkovKernel (canonicalJacobiTransitionKernel n a b θ ha hb hθ T) := by
  unfold canonicalJacobiTransitionKernel
  infer_instance

theorem canonical_laguerre_kernel_semigroup (n : ℕ)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (s t : ℝ≥0) :
    canonicalLaguerreTransitionKernel n d θ hd hθ (s+t) =
      canonicalLaguerreTransitionKernel n d θ hd hθ t ∘ₖ
        canonicalLaguerreTransitionKernel n d θ hd hθ s :=
  laguerreSourceTransitionKernel_semigroup (faithfulFilteredBrownianBasis n) d θ hd hθ s t

theorem canonical_jacobi_kernel_semigroup (n : ℕ)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (s t : ℝ≥0) :
    canonicalJacobiTransitionKernel n a b θ ha hb hθ (s+t) =
      canonicalJacobiTransitionKernel n a b θ ha hb hθ t ∘ₖ
        canonicalJacobiTransitionKernel n a b θ ha hb hθ s :=
  jacobiSourceTransitionKernel_semigroup (faithfulFilteredBrownianBasis n) a b θ ha hb hθ s t

theorem canonical_laguerre_kernel_intertwining (n : ℕ)
    (d θ : ℝ) (hd : 2 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      canonicalLaguerreTransitionKernel (n+1) (d-2) θ (sub_nonneg.mpr hd) hθ T =
    canonicalLaguerreTransitionKernel n d θ (le_trans (by norm_num : (0 : ℝ) ≤ 2) hd) hθ T ∘ₖ
      dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) :=
  laguerre_source_kernel_intertwining n (faithfulFilteredBrownianBasis n)
    (faithfulFilteredBrownianBasis (n+1)) d θ hd hθ T

theorem canonical_jacobi_kernel_intertwining (n : ℕ)
    (a b θ : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      canonicalJacobiTransitionKernel (n+1) (a-1) (b-1) θ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) hθ T =
    canonicalJacobiTransitionKernel n a b θ (le_trans (by norm_num : (0 : ℝ) ≤ 1) ha)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) hb) hθ T ∘ₖ
      dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) :=
  jacobi_source_kernel_intertwining n (faithfulFilteredBrownianBasis n)
    (faithfulFilteredBrownianBasis (n+1)) a b θ ha hb hθ T

end LaguerreGeneral.Internal
