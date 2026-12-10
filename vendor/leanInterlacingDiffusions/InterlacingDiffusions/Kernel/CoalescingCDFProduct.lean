module

public import InterlacingDiffusions.Kernel.CoalescingCDFCollision
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkov
public import InterlacingDiffusions.Analysis.IidVandermonde
import Mathlib.Tactic

/-! Genuine independent full-law CDF product action behind the Proposition2.5
determinant. Full scalar probability mass, including absorbed endpoint atoms,
is essential for the constant strict-indicator terms. No coalescing process is
constructed by this independent-product representation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped NNReal ENNReal BigOperators Topology
namespace InterlacingDiffusions

/-- Right-inclusive CDF of the actual full scalar transition law. -/
def fullScalarCDF (q : ℝ≥0 → ℝ → Measure ℝ) (t : ℝ≥0) (a b : ℝ) : ℝ :=
  (q t a).real (Iic b)

/-- The literal zero-time CDF determinant as a terminal vector test. -/
def coalescingCDFTerminal {n : ℕ} (v : Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  coalescingCDFDet (fun a b => if a ≤ b then 1 else 0) y v

lemma integral_threshold_indicator (μ : Measure ℝ) (v : ℝ) :
    (∫ r, (if r ≤ v then (1 : ℝ) else 0) ∂μ) = μ.real (Iic v) := by
  exact integral_indicator_one (s := Iic v) measurableSet_Iic

/-- Full independent scalar probability laws give the actual CDF determinant
as their product-transition action on the literal terminal determinant test. -/
theorem independentTransitionAction_coalescingCDFTerminal {n : ℕ}
    (q : ℝ≥0 → ℝ → Measure ℝ) (t : ℝ≥0) (z v : Fin n → ℝ)
    [∀ i, IsProbabilityMeasure (q t (z i))] :
    independentTransitionAction q t (coalescingCDFTerminal v) z =
      coalescingCDFDet (fullScalarCDF q t) z v := by
  let f := fun i j (r : ℝ) => (if r ≤ v j then (1 : ℝ) else 0) - if i < j then 1 else 0
  have hi (i j : Fin n) : Integrable (fun r : ℝ => if r ≤ v j then (1 : ℝ) else 0) (q t (z i)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hf (i j : Fin n) : Integrable (f i j) (q t (z i)) :=
    (hi i j).sub (integrable_const _)
  have hh := integral_det_rows_pi (fun i => q t (z i)) f hf
  change (∫ y : Fin n → ℝ, (Matrix.of (fun i j => f i j (y i))).det
    ∂Measure.pi (fun i => q t (z i))) = _
  rw [hh]
  apply congrArg Matrix.det
  ext i j
  change (∫ r, ((if r ≤ v j then (1 : ℝ) else 0) - if i < j then 1 else 0) ∂q t (z i)) =
    (q t (z i)).real (Iic (v j)) - if i < j then 1 else 0
  rw [integral_sub (hi i j) (integrable_const _),integral_threshold_indicator]

  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

/-- The genuine independent product action has the exact same adjacent
collision recursion as the coalesced ordered terminal event. -/
theorem independentTransitionAction_coalescingCDF_adjacent_collision {n : ℕ}
    (q : ℝ≥0 → ℝ → Measure ℝ) (t : ℝ≥0) (z v : Fin (n+1) → ℝ)
    [∀ a, IsProbabilityMeasure (q t a)] (i : Fin n) (hcollision : z i.castSucc = z i.succ) :
    independentTransitionAction q t (coalescingCDFTerminal v) z =
      independentTransitionAction q t (coalescingCDFTerminal (v ∘ i.succ.succAbove)) (z ∘ i.succ.succAbove) := by
  rw [independentTransitionAction_coalescingCDFTerminal,independentTransitionAction_coalescingCDFTerminal]
  exact coalescingCDFDet_adjacent_collision (fullScalarCDF q t) z v i hcollision

end InterlacingDiffusions
