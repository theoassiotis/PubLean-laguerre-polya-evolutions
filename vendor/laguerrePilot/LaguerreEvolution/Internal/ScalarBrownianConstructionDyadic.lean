module

public import LaguerreEvolution.Internal.ScalarBrownianConstructionBounds
public import LaguerreEvolution.Internal.BrownianDyadicProbability
import Mathlib.Tactic

/-! Actual Brownian laws supply the dyadic probability estimates. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal.ScalarBrownianConstruction

lemma coe_brownianDyadicGrid_succ_sub (k j : ℕ) :
    ((brownianDyadicGrid k (j+1) : ℝ≥0) : ℝ) - brownianDyadicGrid k j = (2 : ℝ)⁻¹ ^ k := by
  simp only [brownianDyadicGrid, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  rw [← sub_div, add_sub_cancel_left, inv_pow]
  exact one_div _

lemma dyadic_increment_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (k j : ℕ) :
    (∫ ω, (B (brownianDyadicGrid k (j+1)) ω-B (brownianDyadicGrid k j) ω)^4 ∂P) =
      3 * (1/4 : ℝ)^k := by
  rw [increment_fourth_moment hB, coe_brownianDyadicGrid_succ_sub,
    ← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num

/-- On one common probability-one event, every natural compact time interval has
all sufficiently fine adjacent dyadic increments bounded by a summable geometric sequence. -/
theorem ae_dyadic_increments_eventually_small {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ k in atTop, ∀ j, j < N*2^k →
      ‖B (brownianDyadicGrid k (j+1)) ω-B (brownianDyadicGrid k j) ω‖ < (7/8 : ℝ)^k := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  exact dyadic_fourth_moment_eventually_small B 3 (by norm_num)
    (fun k j => integrable_increment_fourth hB _ _)
    (fun k j => (dyadic_increment_fourth_moment hB k j).le)

end LaguerreGeneral.Internal.ScalarBrownianConstruction
