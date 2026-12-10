module

public import GLNSpde.Finite.LogInteriorBridgeGlobalConditional

/-! Local avoidance in the canonical global finite-window conditional law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

def globalInteriorBridgeFullExterior (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n))
    (a b : Time) (p : LogRowPath n) : Fin n → Path ℝ :=
  interiorBridgeErasedRow S a b (interiorGLBrownianCoordinates θ x p)

theorem measurable_globalInteriorBridgeFullExterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) :
    Measurable (globalInteriorBridgeFullExterior θ x S a b) :=
  (measurable_interiorBridgeErasedRow S a b).comp (measurable_interiorGLBrownianCoordinates θ x)

theorem interiorGLRowFromBrownian_inverse (θ : ℝ) (x : Fin n → ℝ) (p : LogRowPath n) :
    interiorGLRowFromBrownian θ x (interiorGLBrownianCoordinates θ x p) = p := by
  ext t i
  change x i + glLogDrift θ n * (t : ℝ) + (p t i - x i - glLogDrift θ n * (t : ℝ)) = p t i
  ring

theorem interiorGLRowFromBrownian_clip (θ : ℝ) (x : Fin n → ℝ) (H : Time)
    (e : Fin n → Path ℝ) {t : Time} (ht : t ≤ H) :
    interiorGLRowFromBrownian θ x (clipInteriorBridgeExterior H e) t =
      interiorGLRowFromBrownian θ x e t := by
  ext i
  change x i + glLogDrift θ n * (t : ℝ) + e i (min t H) = _
  rw [min_eq_left ht]
  rfl

theorem globalInteriorBridgeExterior_ae_good (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    ∀ᵐ e ∂(globalLogDoobLaw θ x).map (globalInteriorBridgeExterior θ x.val S a b H),
      e ∈ interiorGLBridgeGoodExterior θ x.val a b H := by
  apply (ae_map_iff (measurable_globalInteriorBridgeExterior θ x.val S a b H).aemeasurable
    (measurableSet_interiorGLBridgeGoodExterior θ x.val a b H)).mpr
  filter_upwards [globalLogDoobLaw_strict θ x] with p hp
  intro t ht
  change StrictMono (interiorGLRowFromBrownian θ x.val
    (clipInteriorBridgeExterior H (globalInteriorBridgeFullExterior θ x.val S a b p)) t)
  have htH : t ≤ H := ht.elim (fun h => h.2.trans (hab.le.trans hbH)) (fun h => h.2)
  rw [interiorGLRowFromBrownian_clip θ x.val H _ htH]
  have htext : t ≤ a ∨ b ≤ t := ht.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1)
  rw [globalInteriorBridgeFullExterior,
    interiorGLRowFromBrownian_erased_of_exterior θ x.val S hab _ htext,
    interiorGLRowFromBrownian_inverse]
  exact hp t

/-- The actual global conditional bridge law on a finite exterior window
depends only on local avoidance on [a,b]. -/
theorem globalInteriorBridge_local_condDistrib (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := globalInteriorBridgeExterior θ x.val S a b H
    let Y := globalInteriorBridgeResidual θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    condDistrib Y X (globalLogDoobLaw θ x) =ᵐ[(globalLogDoobLaw θ x).map X]
      fun e => (μ {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
        μ.restrict {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b} := by
  dsimp only
  filter_upwards [globalInteriorBridge_condDistrib θ x S hab hbH,
    globalInteriorBridgeExterior_ae_good θ x S hab hbH] with e hcond he
  have hae : {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H} =ᵐ[
      (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)]
      {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b} := by
    filter_upwards [constructedInteriorBridgeResidual_ae_support S hab] with r hr
    exact propext (interiorGLBridgeSurvival_iff_local θ x.val S hbH e he r hr)
  rw [hcond, measure_congr hae, Measure.restrict_congr_set hae]

/-- Local resampling kernels are unchanged by retaining a larger exterior
horizon. -/
theorem interiorGLBridgeLocalSurvival_clip (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b H : Time} (hbH : b ≤ H) (e : Fin n → Path ℝ) :
    {r | (clipInteriorBridgeExterior H e, r) ∈ interiorGLBridgeLocalSurvival θ x S a b} =
      {r | (e, r) ∈ interiorGLBridgeLocalSurvival θ x S a b} := by
  ext r
  change (∀ t ∈ Icc a b, StrictMono _) ↔ (∀ t ∈ Icc a b, StrictMono _)
  constructor <;> intro h t ht
  · rw [← interiorGLBridgeReconstruction_clip_exterior θ x S a H e r (ht.2.trans hbH)]
    exact h t ht
  · rw [interiorGLBridgeReconstruction_clip_exterior θ x S a H e r (ht.2.trans hbH)]
    exact h t ht

end GLNSpde
