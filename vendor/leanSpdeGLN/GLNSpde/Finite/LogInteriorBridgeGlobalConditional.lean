module

public import GLNSpde.Finite.LogInteriorBridgeGlobalLaw

/-! Exact conditional interior bridge law on every finite exterior window
of the global canonical strict GL process. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

def clipInteriorBridgeExterior (H : Time) (e : Fin n → Path ℝ) : Fin n → Path ℝ :=
  fun i => clipContinuousPath H (e i)

theorem measurable_clipInteriorBridgeExterior (H : Time) :
    Measurable (clipInteriorBridgeExterior (n := n) H) :=
  Measurable.of_eval fun i => (clipContinuousPath_continuous H).measurable.comp (measurable_pi_apply i)

theorem interiorGLBridgeReconstruction_clip_exterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a H : Time) (e : Fin n → Path ℝ) (r : S → Path ℝ)
    {t : Time} (ht : t ≤ H) :
    interiorGLBridgeReconstruction θ x S a (clipInteriorBridgeExterior H e, r) t =
      interiorGLBridgeReconstruction θ x S a (e, r) t := by
  classical
  funext i
  unfold interiorGLBridgeReconstruction interiorGLRowFromBrownian
  change _ + interiorBridgeReconstructRow S a (clipInteriorBridgeExterior H e, r) i t =
    _ + interiorBridgeReconstructRow S a (e, r) i t
  congr 1
  by_cases hi : i ∈ S <;>
    simp [interiorBridgeReconstructRow, hi, clipInteriorBridgeExterior, clipContinuousPath_apply,
      min_eq_left ht]

private theorem clippedInterior_changedMeasure (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    endpointWeightedSurvivalMeasure (constructedLogBrownianMeasure n)
      (fun ω => clipInteriorBridgeExterior H (constructedInteriorBridgeExterior S a b ω))
      (constructedInteriorBridgeResidual S a b)
      (interiorGLBridgeSurvival θ x.val S a H) (interiorGLBridgeEndpointWeight θ x.val H) =
      constructedLogDoobMeasure θ x H := by
  have hs : (fun ω => (clipInteriorBridgeExterior H (constructedInteriorBridgeExterior S a b ω),
        constructedInteriorBridgeResidual S a b ω)) ⁻¹' interiorGLBridgeSurvival θ x.val S a H =
      (fun ω => (constructedInteriorBridgeExterior S a b ω,
        constructedInteriorBridgeResidual S a b ω)) ⁻¹' interiorGLBridgeSurvival θ x.val S a H := by
    ext ω
    change (∀ t ≤ H, StrictMono _) ↔ (∀ t ≤ H, StrictMono _)
    constructor <;> intro h t ht
    · rw [← interiorGLBridgeReconstruction_clip_exterior θ x.val S a H _ _ ht]
      exact h t ht
    · rw [interiorGLBridgeReconstruction_clip_exterior θ x.val S a H _ _ ht]
      exact h t ht
  have hw : (fun ω => interiorGLBridgeEndpointWeight θ x.val H
      (clipInteriorBridgeExterior H (constructedInteriorBridgeExterior S a b ω))) =
      fun ω => interiorGLBridgeEndpointWeight θ x.val H (constructedInteriorBridgeExterior S a b ω) := by
    funext ω
    unfold interiorGLBridgeEndpointWeight
    congr 1
    funext i
    simp [clipInteriorBridgeExterior]
  unfold endpointWeightedSurvivalMeasure
  rw [hs, hw]
  exact interiorGLBridge_changedMeasure θ x S hab hbH

private theorem clippedInterior_condDistrib (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := fun ω => clipInteriorBridgeExterior H (constructedInteriorBridgeExterior S a b ω)
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    condDistrib Y X Q =ᵐ[Q.map X] fun e =>
      (μ {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H})⁻¹ •
        μ.restrict {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H} := by
  have hX : Measurable (fun ω => clipInteriorBridgeExterior H
      (constructedInteriorBridgeExterior S a b ω)) :=
    (measurable_clipInteriorBridgeExterior H).comp (measurable_constructedInteriorBridgeExterior S a b)
  have hY := measurable_constructedInteriorBridgeResidual S a b
  have hind := (constructedInteriorBridge_independent S hab).comp
    (measurable_clipInteriorBridgeExterior H) measurable_id
  have hQ := clippedInterior_changedMeasure θ x S hab hbH
  have : IsFiniteMeasure (endpointWeightedSurvivalMeasure (constructedLogBrownianMeasure n)
      (fun ω => clipInteriorBridgeExterior H (constructedInteriorBridgeExterior S a b ω))
      (constructedInteriorBridgeResidual S a b)
      (interiorGLBridgeSurvival θ x.val S a H) (interiorGLBridgeEndpointWeight θ x.val H)) := by
    rw [hQ]
    infer_instance
  simpa only [hQ] using endpointWeightedSurvival_condDistrib hX hY hind
    (interiorGLBridgeSurvival θ x.val S a H) (measurableSet_interiorGLBridgeSurvival θ x.val S a H)
    (interiorGLBridgeEndpointWeight θ x.val H) (measurable_interiorGLBridgeEndpointWeight θ x.val H)

/-- Equal actual joint laws identify regular conditional laws, with the
actual first-coordinate marginal retained. -/
theorem condDistrib_eq_of_jointLaw {Ω Ω' E A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : Ω → E} {Y : Ω → A} {X' : Ω' → E} {Y' : Ω' → A}
    (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X') (hY' : Measurable Y')
    (hjoint : P.map (fun ω => (X ω, Y ω)) = Q.map (fun ω => (X' ω, Y' ω))) :
    condDistrib Y X P =ᵐ[P.map X] condDistrib Y' X' Q := by
  have hmarg := congrArg Measure.fst hjoint
  rw [Measure.fst_map_prodMk hX hY, Measure.fst_map_prodMk hX' hY'] at hmarg
  apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable
  rw [hmarg, compProd_map_condDistrib hX'.aemeasurable hY'.aemeasurable]
  exact hjoint

/-- Actual global canonical conditional bridge law given every exterior
coordinate retained up to a finite horizon. The limit to the full
unbounded-time exterior is a further sigma-algebra extension step. -/
theorem globalInteriorBridge_condDistrib (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := globalInteriorBridgeExterior θ x.val S a b H
    let Y := globalInteriorBridgeResidual θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    condDistrib Y X (globalLogDoobLaw θ x) =ᵐ[(globalLogDoobLaw θ x).map X]
      fun e => (μ {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H})⁻¹ •
        μ.restrict {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H} := by
  have hX := measurable_globalInteriorBridgeExterior θ x.val S a b H
  have hY := measurable_globalInteriorBridgeResidual θ x.val S a b
  have hX' : Measurable (fun ω => clipInteriorBridgeExterior H
      (constructedInteriorBridgeExterior S a b ω)) :=
    (measurable_clipInteriorBridgeExterior H).comp (measurable_constructedInteriorBridgeExterior S a b)
  have hY' := measurable_constructedInteriorBridgeResidual S a b
  have hJoint := globalInteriorBridge_jointLaw θ x S hab.le hbH (le_rfl : H ≤ H)
  change (globalLogDoobLaw θ x).map (fun p =>
      (globalInteriorBridgeExterior θ x.val S a b H p, globalInteriorBridgeResidual θ x.val S a b p)) =
    (constructedLogDoobMeasure θ x H).map (fun ω =>
      (clipInteriorBridgeExterior H (constructedInteriorBridgeExterior S a b ω),
        constructedInteriorBridgeResidual S a b ω)) at hJoint
  have hEq := condDistrib_eq_of_jointLaw hX hY hX' hY' hJoint
  have hmarg := congrArg Measure.fst hJoint
  rw [Measure.fst_map_prodMk hX hY, Measure.fst_map_prodMk hX' hY'] at hmarg
  have hc := clippedInterior_condDistrib θ x S hab hbH
  dsimp only at hc
  rw [← hmarg] at hc
  exact hEq.trans hc

end GLNSpde
