module

public import GLNSpde.Finite.LogInteriorBridgeGlobalResampling
public import GLNSpde.Finite.LogInteriorBridgeGlobalPhysical

/-! Full exterior and nearest-wall Gibbs identities for the actual global
finite GL log law. The finite-to-infinite Gibbs limit is separate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- The literal exterior coordinate vector of a global log path. -/
def globalInteriorLogExterior (S : Set (Fin n)) (a b : Time)
    (p : LogRowPath n) (q : InteriorBridgeExterior S a b) : ℝ := p q.val.2 q.val.1

theorem globalInteriorBridgeFullExterior_comap (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b : Time} (hab : a < b) :
    MeasurableSpace.comap (globalInteriorBridgeFullExterior θ x S a b) inferInstance =
      MeasurableSpace.comap (globalInteriorLogExterior S a b) inferInstance := by
  have he : MeasurableSpace.comap (globalInteriorBridgeFullExterior θ x S a b) inferInstance =
      MeasurableSpace.comap (interiorBridgeExterior S a b
        (fun i (p : LogRowPath n) => interiorGLBrownianCoordinates θ x p i)) inferInstance :=
    interiorBridgeErasedRow_comap_eq_exterior S hab
  rw [he]
  apply le_antisymm
  · refine MeasurableSpace.comap_le_comap_of_eq_comp
      (fun e : InteriorBridgeExterior S a b → ℝ => fun q =>
        e q - x q.val.1 - glLogDrift θ n * (q.val.2 : ℝ))
      (Measurable.of_eval fun q => ((measurable_pi_apply q).sub measurable_const).sub measurable_const) ?_
    rfl
  · refine MeasurableSpace.comap_le_comap_of_eq_comp
      (fun e : InteriorBridgeExterior S a b → ℝ => fun q =>
        x q.val.1 + glLogDrift θ n * (q.val.2 : ℝ) + e q)
      (Measurable.of_eval fun q => measurable_const.add (measurable_pi_apply q)) ?_
    funext p q
    change p q.val.2 q.val.1 = x q.val.1 + glLogDrift θ n * (q.val.2 : ℝ) +
      (p q.val.2 q.val.1 - x q.val.1 - glLogDrift θ n * (q.val.2 : ℝ))
    ring

/-- The finite global Gibbs identity conditions on the source's literal
exterior, with both endpoints included. -/
theorem globalInteriorBridge_gibbs_condExp (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b : Time} (hab : a < b)
    (f : (S → C(Window a b, ℝ)) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ q, ‖f q‖ ≤ C) :
    let X := globalInteriorBridgeFullExterior θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    (globalLogDoobLaw θ x)[fun p => f (interiorBridgeSelectedWindow S a b p) |
      MeasurableSpace.comap (globalInteriorLogExterior S a b) inferInstance] =ᵐ[globalLogDoobLaw θ x]
        fun p => ∫ r, f (interiorBridgeSelectedWindow S a b
          (interiorGLBridgeReconstruction θ x.val S a (X p, r)))
          ∂((μ {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b})⁻¹ •
            μ.restrict {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b}) := by
  rw [← globalInteriorBridgeFullExterior_comap θ x.val S hab]
  exact globalInteriorBridge_fullExterior_condExp θ x S hab f hf C hC

/-- Consecutive-block finite Gibbs resampling for the actual global law,
with the exact source exterior and its nearest two walls. -/
theorem globalInteriorBridge_block_gibbs_condExp {n l k : ℕ} (hlk : l + k ≤ n)
    (θ : ℝ) (x : StrictY n) {a b : Time} (hab : a < b)
    (f : BridgePaths a b k → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ q, ‖f q‖ ≤ C) :
    let S := interiorBridgeBlock n l k
    let X := globalInteriorBridgeFullExterior θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    (globalLogDoobLaw θ x)[fun p => f (interiorBridgeBlockWindow hlk a b p) |
      MeasurableSpace.comap (globalInteriorLogExterior S a b) inferInstance] =ᵐ[globalLogDoobLaw θ x]
        fun p => ∫ r, f (interiorBridgeBlockWindow hlk a b
          (interiorGLBridgeReconstruction θ x.val S a (X p, r)))
          ∂((μ {r | (X p, r) ∈ interiorGLBridgeBlockAvoidance hlk θ x.val a b})⁻¹ •
            μ.restrict {r | (X p, r) ∈ interiorGLBridgeBlockAvoidance hlk θ x.val a b}) := by
  let S := interiorBridgeBlock n l k
  let F : (S → C(Window a b, ℝ)) → ℝ := fun q => f (fun i => q (interiorBridgeBlockIndex hlk i))
  have hF : Measurable F := hf.comp (Measurable.of_eval fun i => measurable_pi_apply (interiorBridgeBlockIndex hlk i))
  have h := globalInteriorBridge_gibbs_condExp θ x S hab F hF C (fun q => hC _)
  filter_upwards [h, globalLogDoobLaw_strict θ x] with p hp hstrict
  have he : {r | (globalInteriorBridgeFullExterior θ x.val S a b p, r) ∈
        interiorGLBridgeLocalSurvival θ x.val S a b} =
      {r | (globalInteriorBridgeFullExterior θ x.val S a b p, r) ∈
        interiorGLBridgeBlockAvoidance hlk θ x.val a b} := by
    ext r
    exact interiorGLBridgeLocalSurvival_iff_block hlk θ x.val a b
      (interiorGLBrownianCoordinates θ x.val p)
      (fun t _ => by rw [interiorGLRowFromBrownian_inverse]; exact hstrict t) r
  rw [← he]
  exact hp


/-- The global local-avoidance normalizer is strictly positive almost surely;
the conditional formula therefore retains its probability-law meaning. -/
theorem globalInteriorBridge_local_survival_nonzero (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b : Time} (hab : a < b) :
    let X := globalInteriorBridgeFullExterior θ x.val S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    ∀ᵐ p ∂globalLogDoobLaw θ x,
      μ {r | (X p, r) ∈ interiorGLBridgeLocalSurvival θ x.val S a b} ≠ 0 := by
  let X := globalInteriorBridgeExterior θ x.val S a b b
  let Y := globalInteriorBridgeResidual θ x.val S a b
  have hc := globalInteriorBridge_local_condDistrib θ x S hab (H := b) le_rfl
  filter_upwards [ae_of_ae_map (measurable_globalInteriorBridgeExterior θ x.val S a b b).aemeasurable hc]
    with p hp
  have hu : condDistrib Y X (globalLogDoobLaw θ x) (X p) Set.univ = 1 := measure_univ
  rw [hp] at hu
  have he := interiorGLBridgeLocalSurvival_clip θ x.val S (a := a) (H := b) le_rfl
    (globalInteriorBridgeFullExterior θ x.val S a b p)
  change _ = _ at he
  intro hz
  change _ = _ at hu
  rw [show globalInteriorBridgeExterior θ x.val S a b b p = clipInteriorBridgeExterior b
    (globalInteriorBridgeFullExterior θ x.val S a b p) from rfl, he, hz] at hu
  simpa [hz] using hu


/-- The global residual reference reconstructs exactly the source's product
Brownian bridge law at the observed endpoints. -/
theorem globalInteriorBridge_reference_block {n l k : ℕ} (hlk : l + k ≤ n)
    (θ : ℝ) (x : Fin n → ℝ) {a b : Time} (hab : a < b) (p : LogRowPath n) :
    let S := interiorBridgeBlock n l k
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    μ.map (fun r => interiorBridgeBlockWindow hlk a b
      (interiorGLBridgeReconstruction θ x S a
        (globalInteriorBridgeFullExterior θ x S a b p, r))) =
      bridges interiorBridgeWienerLaw a b
        (fun i => p a (interiorBridgeBlockIndex hlk i).val)
        (fun i => p b (interiorBridgeBlockIndex hlk i).val) := by
  simpa only [globalInteriorBridgeFullExterior, interiorGLRowFromBrownian_inverse] using
    constructedInteriorBridgeResidual_reference_block hlk θ x hab
      (interiorGLBrownianCoordinates θ x p)

end GLNSpde
