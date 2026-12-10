import ISDE.Intertwiners.PhysicalPositiveBoundary
import ISDE.Finite.SymmetricCoreTests

/-! The paper's linked generator approximation specialized to the actual
finite inverse-Laguerre spectral dynamics. -/

open Filter
open scoped ContDiff Topology ZeroAtInfty

namespace ISDE

open Approximation ISDE.Finite

local notation "Pₙ[" η "]" => fun n => finiteMatrixEigenvalueSemigroup η (n+1)
local notation "Fₙ[" η "]" => fun n => isFeller_finiteMatrixEigenvalueSemigroup η (n+1)
local notation "F[" η "]" => isFeller_inverseLaguerreBoundarySemigroup η
local notation "πₛ" => fun n => pullbackUnscaledCLM (Nat.succ_pos n)

/-- One linked symmetric test and its generator value have the two
uniform graph estimates, using the actual finite and boundary generators. -/
theorem inverseLaguerre_linked_symmetric_generator_approximation (η : ℝ) (k : ℕ)
    {f : (Fin (k+1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k+1))) (z : Fin (k+1) → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    let v := finiteSymmetricTestC0 f hf.continuous hK
    let g := symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK
    let J := c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k)
    let Jn := fun n => c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
      (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
    HasGeneratorValue (F[η]).operator (J v) (J g) ∧
      (∀ n, HasGeneratorValue ((Fₙ[η]) (n+k)).operator (Jn n v) (Jn n g)) ∧
      Tendsto (fun n => ‖Jn n v - pullbackUnscaled (Nat.succ_pos (n+k)) (J v)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖Jn n g - pullbackUnscaled (Nat.succ_pos (n+k)) (J g)‖) atTop (𝓝 0) :=
  positive_linked_generator_approximation (Pₙ[η]) (finiteMatrixEigenvalueSemigroup_intertwines η)
    (Fₙ[η]) finiteOrderedWindowSplineIdentity gaussianBoundaryOrderedSplineIdentity k
    (finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hf hsym hK)

/-- The physical finite semigroups converge on each C₀ test, uniformly
over bounded times and the initial rows, given the symmetric finite cores. -/
theorem eventually_uniform_inverseLaguerre_semigroup_of_finite_symmetric_core (η : ℝ)
    (hC : ∀ n, IsGeneratorCore ((Fₙ[η]) n).operator (finiteSymmetricCoreTests (n+1)))
    (f : C₀(OmegaPlus, ℝ)) (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≤ T, ‖((Fₙ[η]) n).operator t ((πₛ) n f) - (πₛ) n ((F[η]).operator t f)‖ < ε := by
  let F := F[η]
  let Fn := Fₙ[η]
  exact eventually_uniform_semigroup_of_resolvent (π := πₛ)
    F.norm_operator_apply_le (fun n => (Fn n).norm_operator_apply_le)
    F.continuous_operator (fun n => (Fn n).continuous_operator)
    F.operator_add (fun n => (Fn n).operator_add)
    F.operator_zero (fun n => (Fn n).operator_zero)
    (fun n => norm_pullbackUnscaled_le (Nat.succ_pos n))
    F.generatorResolvent_one (fun n => (Fn n).generatorResolvent_one)
    F.norm_generatorResolvent_one_apply_le (fun n => (Fn n).norm_generatorResolvent_one_apply_le)
    (positive_generator_resolvent_tendsto (Pₙ[η]) (finiteMatrixEigenvalueSemigroup_intertwines η)
      (Fₙ[η]) finiteOrderedWindowSplineIdentity gaussianBoundaryOrderedSplineIdentity
      (fun n => finiteSymmetricCoreTests (n+1)) hC) f T hε

end ISDE
