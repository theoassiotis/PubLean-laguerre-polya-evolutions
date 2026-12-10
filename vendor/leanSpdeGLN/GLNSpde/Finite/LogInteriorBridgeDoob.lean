module

public import GLNSpde.Finite.LogInteriorBridgeLaw

/-! Arbitrary-window finite-block conditional bridge laws for the actual
logarithmic Vandermonde Doob process. The conditioning variable encodes all
unresampled paths and all selected exterior path segments. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- Add the deterministic starting row and common log drift to Brownian
coordinate paths. -/
def interiorGLRowFromBrownian (θ : ℝ) (x : Fin n → ℝ)
    (p : Fin n → Path ℝ) : LogRowPath n :=
  ⟨fun t i => x i + glLogDrift θ n * (t : ℝ) + p i t,
    continuous_pi fun i =>
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add (p i).continuous⟩

theorem measurable_interiorGLRowFromBrownian (θ : ℝ) (x : Fin n → ℝ) :
    Measurable (interiorGLRowFromBrownian θ x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact Measurable.of_eval fun i => measurable_const.add
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- Continuous full-row reconstruction from an exterior row and the
centered residual family in the selected window. -/
def interiorGLBridgeReconstruction (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n)) (a : Time)
    (q : (Fin n → Path ℝ) × (S → Path ℝ)) : LogRowPath n :=
  interiorGLRowFromBrownian θ x (interiorBridgeReconstructRow S a q)

theorem measurable_interiorGLBridgeReconstruction (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a : Time) : Measurable (interiorGLBridgeReconstruction θ x S a) :=
  (measurable_interiorGLRowFromBrownian θ x).comp (measurable_interiorBridgeReconstructRow S a)

/-- Actual survival of the entire reconstructed row up to the horizon. -/
def interiorGLBridgeSurvival (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a H : Time) :
    Set ((Fin n → Path ℝ) × (S → Path ℝ)) :=
  {q | ∀ t ≤ H, StrictMono (interiorGLBridgeReconstruction θ x S a q t)}

theorem measurableSet_interiorGLBridgeSurvival (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a H : Time) :
    MeasurableSet (interiorGLBridgeSurvival θ x S a H) :=
  (measurableSet_strictOrderedPathWindow H).preimage
    (measurable_interiorGLBridgeReconstruction θ x S a)

/-- The actual exterior conditioning variable, stored as continuous paths
with their selected open interiors replaced by affine interpolation. -/
def constructedInteriorBridgeExterior (S : Set (Fin n)) (a b : Time) :
    ConstructedLogBrownianSpace n → Fin n → Path ℝ :=
  fun ω => interiorBridgeErasedRow S a b (fun i => constructedLogDriverPath n i ω)

/-- The actual selected centered bridges, in elapsed window coordinates. -/
def constructedInteriorBridgeResidual (S : Set (Fin n)) (a b : Time) :
    ConstructedLogBrownianSpace n → S → Path ℝ :=
  fun ω i => interiorBridgeResidualPath a b (constructedLogDriverPath n i.val) ω

theorem measurable_constructedInteriorBridgeExterior (S : Set (Fin n)) (a b : Time) :
    Measurable (constructedInteriorBridgeExterior S a b) :=
  (measurable_interiorBridgeErasedRow S a b).comp
    (Measurable.of_eval fun i => measurable_constructedLogDriverPath n i)

theorem measurable_constructedInteriorBridgeResidual (S : Set (Fin n)) (a b : Time) :
    Measurable (constructedInteriorBridgeResidual S a b) :=
  Measurable.of_eval fun i =>
    measurable_interiorBridgeResidualPath a b (measurable_constructedLogDriverPath n i.val)

theorem constructedInteriorBridge_independent (S : Set (Fin n)) {a b : Time} (hab : a < b) :
    IndepFun (constructedInteriorBridgeExterior S a b) (constructedInteriorBridgeResidual S a b)
      (constructedLogBrownianMeasure n) :=
  (interiorBridgeResidualPath_indep_erased
    (fun i => constructedLogBrownianDriver_brownian n i)
    (constructedLogDriverPath_independent n) S hab).symm

theorem interiorGLBridgeReconstruction_actual (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) (ω : ConstructedLogBrownianSpace n) :
    interiorGLBridgeReconstruction θ x S a
      (constructedInteriorBridgeExterior S a b ω, constructedInteriorBridgeResidual S a b ω) =
      constructedIndependentLogBrownianPath θ x ω := by
  unfold interiorGLBridgeReconstruction constructedInteriorBridgeExterior constructedInteriorBridgeResidual
  rw [interiorBridgeReconstructRow_actual]
  rfl

theorem interiorGLBridgeSurvival_actual (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) (a b H : Time) :
    (fun ω => (constructedInteriorBridgeExterior S a b ω, constructedInteriorBridgeResidual S a b ω)) ⁻¹'
      interiorGLBridgeSurvival θ x.val S a H =
      (collisionEvent (constructedIndependentLogBrownian θ x.val) H)ᶜ := by
  ext ω
  change (∀ t ≤ H, StrictMono (interiorGLBridgeReconstruction θ x.val S a
    (constructedInteriorBridgeExterior S a b ω, constructedInteriorBridgeResidual S a b ω) t)) ↔ _
  rw [interiorGLBridgeReconstruction_actual]
  constructor
  · intro h ⟨t, ht, hbad⟩
    exact hbad (h t ht).injective
  · intro h t ht
    apply strictMono_of_no_collision _ (constructedIndependentLogBrownian_continuous θ x.val ω)
      (by rw [constructedIndependentLogBrownian_zero]; exact x.property) t
    intro u hu
    by_contra hbad
    exact h ⟨u, hu.trans ht, hbad⟩

/-- The Vandermonde factor is measurable in the exterior once the horizon
lies to the right of the resampling window. -/
def interiorGLBridgeEndpointWeight (θ : ℝ) (x : Fin n → ℝ) (H : Time)
    (p : Fin n → Path ℝ) : ℝ≥0∞ :=
  glLogDoobWeight θ H x (fun i => x i + glLogDrift θ n * (H : ℝ) + p i H)

theorem measurable_interiorGLBridgeEndpointWeight (θ : ℝ) (x : Fin n → ℝ) (H : Time) :
    Measurable (interiorGLBridgeEndpointWeight θ x H) :=
  (measurable_glLogDoobWeight θ H x).comp
    (Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval H).comp (measurable_pi_apply i)))

theorem interiorGLBridgeEndpointWeight_actual (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H)
    (ω : ConstructedLogBrownianSpace n) :
    interiorGLBridgeEndpointWeight θ x H (constructedInteriorBridgeExterior S a b ω) =
      glLogDoobWeight θ H x (constructedIndependentLogBrownian θ x H ω) := by
  classical
  unfold interiorGLBridgeEndpointWeight
  congr 1
  funext i
  unfold constructedInteriorBridgeExterior interiorBridgeErasedRow
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, interiorBridgeErasedPath_of_ge hab _ hbH]
    rfl
  · rw [ite_eq_right hi]
    rfl

theorem interiorGLBridge_changedMeasure (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    endpointWeightedSurvivalMeasure (constructedLogBrownianMeasure n)
      (constructedInteriorBridgeExterior S a b) (constructedInteriorBridgeResidual S a b)
      (interiorGLBridgeSurvival θ x.val S a H) (interiorGLBridgeEndpointWeight θ x.val H) =
      constructedLogDoobMeasure θ x H := by
  unfold endpointWeightedSurvivalMeasure constructedLogDoobMeasure glLogDoobPathMeasure
  rw [interiorGLBridgeSurvival_actual]
  congr 1
  funext ω
  exact interiorGLBridgeEndpointWeight_actual θ x.val S hab hbH ω

/-- Finite selected-block resampling given the full exterior, for every
deterministic interior window. The reference selected bridges are
independent scalar Brownian duration bridges, and the endpoint weight
cancels in the conditional law. -/
theorem constructedLogDoobMeasure_interior_bridge_condDistrib (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    condDistrib Y X Q =ᵐ[Q.map X]
      (fun e => (μ {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H})⁻¹ •
        μ.restrict {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H}) := by
  have hQ := interiorGLBridge_changedMeasure θ x S hab hbH
  have : IsFiniteMeasure (endpointWeightedSurvivalMeasure (constructedLogBrownianMeasure n)
      (constructedInteriorBridgeExterior S a b) (constructedInteriorBridgeResidual S a b)
      (interiorGLBridgeSurvival θ x.val S a H) (interiorGLBridgeEndpointWeight θ x.val H)) := by
    rw [hQ]
    infer_instance
  simpa only [hQ] using endpointWeightedSurvival_condDistrib
    (measurable_constructedInteriorBridgeExterior S a b)
    (measurable_constructedInteriorBridgeResidual S a b)
    (constructedInteriorBridge_independent S hab)
    (interiorGLBridgeSurvival θ x.val S a H) (measurableSet_interiorGLBridgeSurvival θ x.val S a H)
    (interiorGLBridgeEndpointWeight θ x.val H) (measurable_interiorGLBridgeEndpointWeight θ x.val H)

theorem constructedInteriorBridgeResidual_product (S : Set (Fin n)) (a b : Time) :
    letI : Fintype S := Fintype.ofFinite S
    (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b) =
      Measure.pi (fun i : S => (constructedLogBrownianMeasure n).map
        (interiorBridgeResidualPath a b (constructedLogDriverPath n i.val))) :=
  interiorBridgeResidualPath_product (constructedLogDriverPath_independent n)
    (measurable_constructedLogDriverPath n) S a b

end GLNSpde
