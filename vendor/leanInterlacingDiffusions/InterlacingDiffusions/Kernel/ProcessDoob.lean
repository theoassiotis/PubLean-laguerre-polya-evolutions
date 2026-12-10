module

public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural
public import InterlacingDiffusions.Kernel.Doob
import Mathlib.Tactic

/-! Actual finite-horizon Doob density data. The weight h may vanish,
including at a cemetery state. Strict positivity is required only for the
initial law in the normalization theorem, never globally. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- Exact all-time kernel eigenrelation and scalar normalization. No
probability-normalized process density or martingale is assumed. -/
structure ProcessDoobEigenData {A : Type*} [MeasurableSpace A]
    (Q : MarkovTransitionFamily A) (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) where
  measurable_h : Measurable h
  finite_h : ∀ a, h a ≠ ∞
  positive_r : ∀ t, r t ≠ 0
  finite_r : ∀ t, r t ≠ ∞
  zero_r : r 0 = 1
  add_r : ∀ s t, r (s+t) = r s * r t
  eigen : ∀ s t, s ≤ t → ∀ a,
    r (t-s) * (∫⁻ b, h b ∂Q.kernel s t a) = h a

/-- Actual terminal/initial density ratio on the original sample space.
ENNReal division is intentional: h can vanish away from the initial support. -/
def processDoobDensity {Ω A : Type*} (Z : ℝ≥0 → Ω → A)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0) : Ω → ℝ≥0∞ :=
  fun ω => r T * h (Z T ω) / h (Z 0 ω)

/-- The genuine finite-horizon change of measure. Its probability property
and consistency are proved from the actual process laws and eigenintegral. -/
def processDoobMeasure {Ω A : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℝ≥0 → Ω → A) (h : A → ℝ≥0∞)
    (r : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0) : Measure Ω :=
  μ.withDensity (processDoobDensity Z h r T)

theorem measurable_processDoobDensity {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, Measurable (Z t))
    (h : A → ℝ≥0∞) (hh : Measurable h) (r : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0) :
    Measurable (processDoobDensity Z h r T) :=
  (measurable_const.mul (hh.comp (hZ T))).div (hh.comp (hZ 0))

end InterlacingDiffusions
