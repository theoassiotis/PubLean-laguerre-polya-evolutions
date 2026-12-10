module

public import GLNSpde.Finite.LogInteriorBridgeLocal




@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- Restrict a continuous row to its selected coordinate window. -/
def interiorBridgeSelectedWindow (S : Set (Fin n)) (a b : Time)
    (p : LogRowPath n) : S → C(Window a b, ℝ) :=
  fun i => ⟨fun t => p t.val i.val,
    ((continuous_apply i.val).comp p.continuous).comp continuous_subtype_val⟩

theorem measurable_interiorBridgeSelectedWindow (S : Set (Fin n)) (a b : Time) :
    Measurable (interiorBridgeSelectedWindow S a b) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply i.val).comp (ContinuousMap.measurable_eval t.val)

/-- The inserted log path is the affine interpolation of the actual log
endpoints plus the inserted centered residual. -/
theorem interiorGLBridgeReconstruction_selected (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b : Time} (hab : a < b)
    (p : Fin n → Path ℝ) (r : S → Path ℝ) (i : S) (t : Window a b) :
    interiorGLBridgeReconstruction θ x S a (interiorBridgeErasedRow S a b p, r) t.val i.val =
      (interiorGLRowFromBrownian θ x p a i.val) +
        bridgeFraction a b t * (interiorGLRowFromBrownian θ x p b i.val -
          interiorGLRowFromBrownian θ x p a i.val) + r i (t.val - a) := by
  classical
  change x i.val + glLogDrift θ n * (t.val : ℝ) +
    interiorBridgeReconstructRow S a (interiorBridgeErasedRow S a b p, r) i.val t.val = _
  simp only [interiorBridgeReconstructRow, dite_eq_left i.property, ContinuousMap.coe_mk,
    interiorBridgeErasedRow, ite_eq_left i.property, interiorBridgeErasedPath_of_mem _ t.property,
    interiorGLRowFromBrownian, bridgeFraction]
  have hd : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  field_simp [hd]
  ring

/-- The arbitrary-window residual is exactly the residual of the Brownian
path appearing in the source bridge, after deterministic recentering. -/
theorem interiorGLBridgeReconstruction_source_bridge (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b : Time} (hab : a < b)
    (p : Fin n → Path ℝ) (ω : ConstructedLogBrownianSpace n)
    (i : S) (t : Window a b) :
    interiorGLBridgeReconstruction θ x S a
      (interiorBridgeErasedRow S a b p, constructedInteriorBridgeResidual S a b ω) t.val i.val =
      brownianBridge a b
        (interiorGLRowFromBrownian θ x p a i.val)
        (interiorGLRowFromBrownian θ x p b i.val)
        (interiorBrownianShiftPath a (constructedLogDriverPath n i.val) ω) t := by
  rw [interiorGLBridgeReconstruction_selected θ x S hab]
  change _ = _ + _ + (constructedLogBrownianDriver n i.val (a + (t.val - a)) ω -
    constructedLogBrownianDriver n i.val a ω) -
      bridgeFraction a b t * (constructedLogBrownianDriver n i.val (a + (b - a)) ω -
        constructedLogBrownianDriver n i.val a ω)
  have ht : t.val - a ≤ b - a := tsub_le_tsub_right t.property.2 a
  change _ + _ + interiorBridgeResidual a b (constructedLogDriverPath n i.val) (t.val - a) ω = _
  rw [interiorBridgeResidual_eq_shift hab.le]
  rw [brownianBridgeResidual, min_eq_left ht]
  have hfrac : ((t.val - a : Time) : ℝ) / (b - a : Time) = bridgeFraction a b t := by
    rw [bridgeFraction, NNReal.coe_sub t.property.1, NNReal.coe_sub hab.le]
  rw [hfrac]
  simp only [interiorBrownianShiftPath, ContinuousMap.coe_mk, constructedLogDriverPath]
  ring

/-- On each coordinate the actual arbitrary-window reference law equals
the standard centered bridge of duration b-a. -/
theorem constructedInteriorBridgeResidual_scalar_map (S : Set (Fin n))
    {a b : Time} (hab : a ≤ b) (i : S) :
    (constructedLogBrownianMeasure n).map
      (interiorBridgeResidualPath a b (constructedLogDriverPath n i.val)) =
      (constructedLogBrownianMeasure n).map
        (brownianBridgeResidualPath (b - a) (constructedLogDriverPath n i.val)) :=
  interiorBridgeResidualPath_map (constructedLogBrownianDriver_brownian n i.val)
    (measurable_constructedLogDriverPath n i.val) hab

/-- The entire selected reference measure is the product of the standard
duration bridge laws, including arbitrary choices of the selected set. -/
theorem constructedInteriorBridgeResidual_standard_product (S : Set (Fin n))
    {a b : Time} (hab : a ≤ b) :
    letI : Fintype S := Fintype.ofFinite S
    (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b) =
      Measure.pi (fun i : S => (constructedLogBrownianMeasure n).map
        (brownianBridgeResidualPath (b - a) (constructedLogDriverPath n i.val))) := by
  rw [constructedInteriorBridgeResidual_product]
  congr 1
  funext i
  exact constructedInteriorBridgeResidual_scalar_map S hab i

end GLNSpde
