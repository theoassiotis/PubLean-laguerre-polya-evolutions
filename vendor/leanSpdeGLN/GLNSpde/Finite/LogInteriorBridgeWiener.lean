module

public import GLNSpde.Finite.LogInteriorBridgeWalls
public import MatrixBougerol.PicardLawTransportBrownian




@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft

/-- The compact-open path laws of two measurable standard Brownian motions
on arbitrary probability spaces agree. -/
theorem brownianContinuousPathLaw_unique {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Ω → Path ℝ} {C : Ω' → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P)
    (hC : IsBrownianReal (fun t ω => C ω t) Q)
    (hBm : Measurable B) (hCm : Measurable C) : P.map B = Q.map C := by
  apply continuousPath_measure_eq_of_raw P Q hBm hCm
  exact (MatrixBougerol.PicardLawTransportBrownian.brownian_path_identDistrib
    hB.toIsPreBrownianReal hC.toIsPreBrownianReal
    (fun t => (ContinuousMap.measurable_eval t).comp hBm)
    (fun t => (ContinuousMap.measurable_eval t).comp hCm)).map_eq

/-- One fixed standard Brownian law on compact-open continuous paths. -/
def interiorBridgeWienerLaw : ProbabilityMeasure (Path ℝ) :=
  ⟨(constructedLogBrownianMeasure 1).map (constructedLogDriverPath 1 0), by infer_instance⟩

theorem interiorBridgeWienerLaw_brownian :
    IsBrownianReal (fun t (p : Path ℝ) => p t) (interiorBridgeWienerLaw : Measure (Path ℝ)) := by
  constructor
  · constructor
    intro I
    let R : Path ℝ → I → ℝ := fun p i => p i.val
    have hR : Measurable R := Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
    refine ⟨hR.aemeasurable, ?_⟩
    change ((constructedLogBrownianMeasure 1).map (constructedLogDriverPath 1 0)).map R = _
    rw [Measure.map_map hR (measurable_constructedLogDriverPath 1 0)]
    exact ((constructedLogBrownianDriver_brownian 1 0).toIsPreBrownianReal.hasLaw I).map_eq
  · exact ae_of_all _ fun p => p.continuous

theorem constructedLogDriverPath_map_wiener {n : ℕ} (i : Fin n) :
    (constructedLogBrownianMeasure n).map (constructedLogDriverPath n i) =
      (interiorBridgeWienerLaw : Measure (Path ℝ)) :=
  brownianContinuousPathLaw_unique (constructedLogBrownianDriver_brownian n i)
    (constructedLogBrownianDriver_brownian 1 0)
    (measurable_constructedLogDriverPath n i) (measurable_constructedLogDriverPath 1 0)

/-- A single common Brownian path law supplies every selected duration
bridge, independently of the original matrix rank and coordinate. -/
theorem constructedInteriorBridgeResidual_wiener_product {n : ℕ} (S : Set (Fin n))
    {a b : Time} (hab : a ≤ b) :
    letI : Fintype S := Fintype.ofFinite S
    (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b) =
      Measure.pi (fun _ : S => (interiorBridgeWienerLaw : Measure (Path ℝ)).map
        (brownianBridgeResidualPath (b - a) (id : Path ℝ → Path ℝ))) := by
  rw [constructedInteriorBridgeResidual_standard_product S hab]
  congr 1
  funext i
  have hR := measurable_brownianBridgeResidualPath (b - a) (B := id) measurable_id
  rw [← constructedLogDriverPath_map_wiener i.val,
    Measure.map_map hR (measurable_constructedLogDriverPath n i.val)]
  rfl

/-- Standard duration residuals reconstruct the source Brownian bridge at
the specified logarithmic endpoints. -/
theorem interiorGLBridgeReconstruction_wiener_bridge {n : ℕ}
    (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n)) {a b : Time} (hab : a < b)
    (p : Fin n → Path ℝ) (U : S → Path ℝ) (i : S) (t : Window a b) :
    interiorGLBridgeReconstruction θ x S a
      (interiorBridgeErasedRow S a b p,
        fun j => brownianBridgeResidualPath (b - a) (id : Path ℝ → Path ℝ) (U j)) t.val i.val =
      brownianBridge a b (interiorGLRowFromBrownian θ x p a i.val)
        (interiorGLRowFromBrownian θ x p b i.val) (U i) t := by
  rw [interiorGLBridgeReconstruction_selected θ x S hab]
  have ht : t.val - a ≤ b - a := tsub_le_tsub_right t.property.2 a
  change _ + _ + brownianBridgeResidual (b - a) (id : Path ℝ → Path ℝ) (t.val - a) (U i) =
    _ + _ + U i (t.val - a) - bridgeFraction a b t * U i (b - a)
  rw [brownianBridgeResidual, min_eq_left ht]
  have hfrac : ((t.val - a : Time) : ℝ) / (b - a : Time) = bridgeFraction a b t := by
    rw [bridgeFraction, NNReal.coe_sub t.property.1, NNReal.coe_sub hab.le]
  rw [hfrac]
  simp only [id_eq]
  ring




theorem constructedInteriorBridgeResidual_reference_window {n : ℕ}
    (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n)) {a b : Time} (hab : a < b)
    (p : Fin n → Path ℝ) :
    letI : Fintype S := Fintype.ofFinite S
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    μ.map (fun r => interiorBridgeSelectedWindow S a b
      (interiorGLBridgeReconstruction θ x S a (interiorBridgeErasedRow S a b p, r))) =
      (Measure.pi (fun _ : S => (interiorBridgeWienerLaw : Measure (Path ℝ)))).map
        (fun U i => brownianBridge a b (interiorGLRowFromBrownian θ x p a i.val)
          (interiorGLRowFromBrownian θ x p b i.val) (U i)) := by
  let : Fintype S := Fintype.ofFinite S
  let R := brownianBridgeResidualPath (b - a) (id : Path ℝ → Path ℝ)
  have hR : Measurable R := measurable_brownianBridgeResidualPath (b - a) measurable_id
  let A : (S → Path ℝ) → S → C(Window a b, ℝ) := fun r =>
    interiorBridgeSelectedWindow S a b
      (interiorGLBridgeReconstruction θ x S a (interiorBridgeErasedRow S a b p, r))
  have hA : Measurable A := (measurable_interiorBridgeSelectedWindow S a b).comp
    ((measurable_interiorGLBridgeReconstruction θ x S a).comp
      (measurable_const.prodMk measurable_id))
  change ((constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)).map A = _
  rw [constructedInteriorBridgeResidual_wiener_product S hab.le]
  have hm : Measurable (fun U : S → Path ℝ => fun i => R (U i)) :=
    Measurable.of_eval fun i => hR.comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi (fun _ : S => hR.aemeasurable), Measure.map_map hA hm]
  congr 1
  funext U i
  ext t
  exact interiorGLBridgeReconstruction_wiener_bridge θ x S hab p U i t

end GLNSpde
