module

public import GLNSpde.Finite.LogInteriorBridgeFiniteBlock
public import GLNSpde.Finite.LogDoobCanonicalDriver

/-! Finite-window bridge data on the actual global canonical logarithmic
law. Exact stopped-law transport supplies its joint exterior and residual
law at every horizon. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- Any measurable observable unchanged by clipping has its exact global
law supplied by the corresponding finite-horizon Doob realization. -/
theorem globalLogDoobLaw_map_clipInvariant {A : Type} [MeasurableSpace A]
    (θ : ℝ) (x : StrictY n) (H : Time) (F : LogRowPath n → A) (hF : Measurable F)
    (hclip : ∀ p, F (clipContinuousPath H p) = F p) :
    (globalLogDoobLaw θ x).map F =
      (constructedLogDoobMeasure θ x H).map
        (fun ω => F (constructedIndependentLogBrownianPath θ x.val ω)) := by
  have he : F ∘ clipContinuousPath H = F := funext hclip
  rw [← he, ← Measure.map_map hF (clipContinuousPath_continuous H).measurable,
    globalLogDoobLaw_clipped, constructedLogDoobStoppedLaw,
    Measure.map_map hF (measurable_constructedLogStoppedPath θ x.val H)]
  congr 1

/-- Remove only the deterministic starting point and base Brownian drift.
This is a path readout, rather than the canonical interacting SDE noise. -/
def interiorGLBrownianCoordinates (θ : ℝ) (x : Fin n → ℝ) (p : LogRowPath n) : Fin n → Path ℝ :=
  fun i => ⟨fun t => p t i - x i - glLogDrift θ n * (t : ℝ),
    (((continuous_apply i).comp p.continuous).sub continuous_const).sub
      (continuous_const.mul NNReal.continuous_coe)⟩

theorem measurable_interiorGLBrownianCoordinates (θ : ℝ) (x : Fin n → ℝ) :
    Measurable (interiorGLBrownianCoordinates θ x) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)).sub
    measurable_const).sub measurable_const

theorem interiorGLBrownianCoordinates_actual (θ : ℝ) (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) :
    interiorGLBrownianCoordinates θ x (constructedIndependentLogBrownianPath θ x ω) =
      fun i => constructedLogDriverPath n i ω := by
  funext i
  ext t
  change (x i + glLogDrift θ n * (t : ℝ) + constructedLogBrownianDriver n i t ω) -
    x i - glLogDrift θ n * (t : ℝ) = constructedLogBrownianDriver n i t ω
  ring

/-- Canonical selected interior residuals on the global log path space. -/
def globalInteriorBridgeResidual (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n))
    (a b : Time) (p : LogRowPath n) : S → Path ℝ :=
  fun i => interiorBridgeResidualPath a b
    (fun p : LogRowPath n => interiorGLBrownianCoordinates θ x p i.val) p

/-- The continuous erased exterior, retained through a specified horizon. -/
def globalInteriorBridgeExterior (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n))
    (a b M : Time) (p : LogRowPath n) : Fin n → Path ℝ :=
  fun i => clipContinuousPath M (interiorBridgeErasedRow S a b
    (interiorGLBrownianCoordinates θ x p) i)

theorem measurable_globalInteriorBridgeResidual (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) :
    Measurable (globalInteriorBridgeResidual θ x S a b) :=
  Measurable.of_eval fun i => measurable_interiorBridgeResidualPath a b
    ((measurable_pi_apply i.val).comp (measurable_interiorGLBrownianCoordinates θ x))

theorem measurable_globalInteriorBridgeExterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b M : Time) :
    Measurable (globalInteriorBridgeExterior θ x S a b M) :=
  Measurable.of_eval fun i => (clipContinuousPath_continuous M).measurable.comp
    ((measurable_pi_apply i).comp ((measurable_interiorBridgeErasedRow S a b).comp
      (measurable_interiorGLBrownianCoordinates θ x)))

private theorem interiorBridgeResidual_congr_prefix {Ω Ω' : Type} {a b H : Time}
    (hab : a ≤ b) (hbH : b ≤ H) (B : Ω → Path ℝ) (C : Ω' → Path ℝ)
    (ω : Ω) (ω' : Ω') (h : ∀ t ≤ H, B ω t = C ω' t) (u : Time) :
    interiorBridgeResidual a b B u ω = interiorBridgeResidual a b C u ω' := by
  rw [interiorBridgeResidual, interiorBridgeResidual,
    h _ ((interiorBridgeTime_mem hab u).2.trans hbH), h a (hab.trans hbH), h b hbH]

theorem globalInteriorBridgeResidual_clip (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b H : Time} (hab : a ≤ b) (hbH : b ≤ H)
    (p : LogRowPath n) :
    globalInteriorBridgeResidual θ x S a b (clipContinuousPath H p) =
      globalInteriorBridgeResidual θ x S a b p := by
  funext i
  ext u
  apply interiorBridgeResidual_congr_prefix hab hbH
  intro t ht
  change p (min t H) i.val - x i.val - glLogDrift θ n * (t : ℝ) =
    p t i.val - x i.val - glLogDrift θ n * (t : ℝ)
  rw [min_eq_left ht]

theorem globalInteriorBridgeExterior_clip (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b M H : Time} (hab : a ≤ b) (hbH : b ≤ H) (hMH : M ≤ H)
    (p : LogRowPath n) :
    globalInteriorBridgeExterior θ x S a b M (clipContinuousPath H p) =
      globalInteriorBridgeExterior θ x S a b M p := by
  classical
  have hres := globalInteriorBridgeResidual_clip θ x S hab hbH p
  funext i
  ext u
  have ht : min u M ≤ H := (min_le_right _ _).trans hMH
  by_cases hi : i ∈ S
  · have hr := congrArg (fun q : S → Path ℝ => q ⟨i, hi⟩ (min u M - a)) hres
    change _ = _ at hr
    change interiorBridgeErasedRow S a b
        (interiorGLBrownianCoordinates θ x (clipContinuousPath H p)) i (min u M) =
      interiorBridgeErasedRow S a b (interiorGLBrownianCoordinates θ x p) i (min u M)
    simp only [interiorBridgeErasedRow, ite_eq_left hi, interiorBridgeErasedPath,
      ContinuousMap.coe_mk]
    change (p (min (min u M) H) i - x i - glLogDrift θ n * ((min u M : Time) : ℝ)) -
        globalInteriorBridgeResidual θ x S a b (clipContinuousPath H p) ⟨i, hi⟩ (min u M - a) =
      (p (min u M) i - x i - glLogDrift θ n * ((min u M : Time) : ℝ)) -
        globalInteriorBridgeResidual θ x S a b p ⟨i, hi⟩ (min u M - a)
    rw [min_eq_left ht, hr]
  · change interiorBridgeErasedRow S a b
        (interiorGLBrownianCoordinates θ x (clipContinuousPath H p)) i (min u M) =
      interiorBridgeErasedRow S a b (interiorGLBrownianCoordinates θ x p) i (min u M)
    simp only [interiorBridgeErasedRow, ite_eq_right hi, interiorGLBrownianCoordinates,
      ContinuousMap.coe_mk, clipContinuousPath, ContinuousMap.comp_apply, min_eq_left ht]

theorem globalInteriorBridgeResidual_actual (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) (ω : ConstructedLogBrownianSpace n) :
    globalInteriorBridgeResidual θ x S a b (constructedIndependentLogBrownianPath θ x ω) =
      constructedInteriorBridgeResidual S a b ω := by
  funext i
  ext u
  change interiorBridgeResidual a b
    (fun p : LogRowPath n => interiorGLBrownianCoordinates θ x p i.val) u
      (constructedIndependentLogBrownianPath θ x ω) =
    interiorBridgeResidual a b (constructedLogDriverPath n i.val) u ω
  unfold interiorBridgeResidual
  simp only [interiorGLBrownianCoordinates_actual]

theorem globalInteriorBridgeExterior_actual (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b M : Time) (ω : ConstructedLogBrownianSpace n) :
    globalInteriorBridgeExterior θ x S a b M (constructedIndependentLogBrownianPath θ x ω) =
      fun i => clipContinuousPath M (constructedInteriorBridgeExterior S a b ω i) := by
  unfold globalInteriorBridgeExterior
  rw [interiorGLBrownianCoordinates_actual]
  rfl

/-- Joint finite-window residual and exterior laws of the actual global
process coincide exactly with the original finite-horizon changed Brownian
realization. -/
theorem globalInteriorBridge_jointLaw (θ : ℝ) (x : StrictY n) (S : Set (Fin n))
    {a b M H : Time} (hab : a ≤ b) (hbH : b ≤ H) (hMH : M ≤ H) :
    (globalLogDoobLaw θ x).map
      (fun p => (globalInteriorBridgeExterior θ x.val S a b M p,
        globalInteriorBridgeResidual θ x.val S a b p)) =
      (constructedLogDoobMeasure θ x H).map
        (fun ω => ((fun i => clipContinuousPath M (constructedInteriorBridgeExterior S a b ω i)),
          constructedInteriorBridgeResidual S a b ω)) := by
  have h := globalLogDoobLaw_map_clipInvariant θ x H
    (fun p => (globalInteriorBridgeExterior θ x.val S a b M p,
      globalInteriorBridgeResidual θ x.val S a b p))
    ((measurable_globalInteriorBridgeExterior θ x.val S a b M).prodMk
      (measurable_globalInteriorBridgeResidual θ x.val S a b))
    (fun p => by rw [globalInteriorBridgeExterior_clip θ x.val S hab hbH hMH,
      globalInteriorBridgeResidual_clip θ x.val S hab hbH])
  simpa only [globalInteriorBridgeExterior_actual, globalInteriorBridgeResidual_actual] using h

end GLNSpde
