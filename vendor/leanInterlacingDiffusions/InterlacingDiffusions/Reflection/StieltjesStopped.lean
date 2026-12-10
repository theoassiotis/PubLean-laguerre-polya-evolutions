module
public import InterlacingDiffusions.Reflection.Stopped
public import InterlacingDiffusions.Reflection.StieltjesPrimitive

/-! Exact stopped integrals against the actual Stieltjes measure. The cutoff
can subsequently be chosen sample by sample. This is a pathwise identity,
not an optional-stopping or stochastic-integral stopping theorem. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
namespace InterlacingDiffusions.Reflection

/-- Stopping the integrator restricts the actual primitive to the same prefix. -/
theorem stieltjesPrimitive_stopped (k : StieltjesFunction ℝ≥0) (L : ℝ≥0 → ℝ)
    (S T : ℝ≥0) :
    stieltjesPrimitive (stoppedStieltjes k S) L T = stieltjesPrimitive k L (min T S) := by
  have heq : Icc (0 : ℝ≥0) T ∩ Iic S = Icc 0 (min T S) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  simp only [stieltjesPrimitive, stoppedStieltjes_measure,
    Measure.restrict_restrict measurableSet_Icc, heq]

/-- The stopped weight is unchanged on the support of the stopped integrator. -/
theorem stieltjesPrimitive_stopped_weight (k : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) (S T : ℝ≥0) :
    stieltjesPrimitive (stoppedStieltjes k S) (fun t => L (min t S)) T =
      stieltjesPrimitive k L (min T S) := by
  rw [stieltjesPrimitive_stopped]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change L (min t S) = L t
  rw [min_eq_left (ht.2.trans (min_le_right _ _))]

/-- The lower-minus-upper primitive uses the same stopped prefix and measures. -/
theorem stieltjesNetPrimitive_stopped (kL kU : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) (S T : ℝ≥0) :
    stieltjesNetPrimitive (stoppedStieltjes kL S) (stoppedStieltjes kU S) L T =
      stieltjesNetPrimitive kL kU L (min T S) := by
  simp only [stieltjesNetPrimitive, stieltjesPrimitive_stopped]

theorem stieltjesNetPrimitive_stopped_weight (kL kU : StieltjesFunction ℝ≥0)
    (L : ℝ≥0 → ℝ) (S T : ℝ≥0) :
    stieltjesNetPrimitive (stoppedStieltjes kL S) (stoppedStieltjes kU S)
      (fun t => L (min t S)) T = stieltjesNetPrimitive kL kU L (min T S) := by
  simp only [stieltjesNetPrimitive, stieltjesPrimitive_stopped_weight]

/-- Samplewise stopping needs no measurable-space or stopping-time premise for
this purely pathwise equality. Such premises are needed for stochastic claims. -/
theorem stieltjesNetPrimitive_random_stopped {Ω : Type*}
    (kL kU : Ω → StieltjesFunction ℝ≥0) (L : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    stieltjesNetPrimitive (stoppedStieltjes (kL ω) (τ ω))
      (stoppedStieltjes (kU ω) (τ ω)) (fun t => L (min t (τ ω)) ω) T =
        stieltjesNetPrimitive (kL ω) (kU ω) (fun t => L t ω) (min T (τ ω)) :=
  stieltjesNetPrimitive_stopped_weight (kL ω) (kU ω) (fun t => L t ω) (τ ω) T

end InterlacingDiffusions.Reflection
