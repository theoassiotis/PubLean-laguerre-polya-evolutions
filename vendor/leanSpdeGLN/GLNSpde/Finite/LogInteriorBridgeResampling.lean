module

public import GLNSpde.Finite.LogInteriorBridgeDoob

/-! Finite Gibbs conditional expectations with the exact exterior of the
actual logarithmic paths. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- Exterior evaluations of the actual logarithmic particle paths. Both
window endpoints and every unselected path are included. -/
def constructedInteriorLogExterior (θ : ℝ) (x : Fin n → ℝ) (S : Set (Fin n)) (a b : Time)
    (ω : ConstructedLogBrownianSpace n) (q : InteriorBridgeExterior S a b) : ℝ :=
  constructedIndependentLogBrownian θ x q.val.2 ω q.val.1

theorem measurable_constructedInteriorLogExterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) :
    Measurable (constructedInteriorLogExterior θ x S a b) :=
  Measurable.of_eval fun q =>
    (measurable_pi_apply q.val.1).comp (((constructedIndependentLogBrownian_adapted θ x q.val.2).mono
      ((constructedLogBrownianFiltration n).le q.val.2)).measurable)

/-- Erasing the Brownian block encodes exactly the exterior of the log
particle paths, since adding the common deterministic affine drift is
coordinatewise invertible. -/
theorem constructedInteriorBridgeExterior_comap_eq_logExterior (θ : ℝ) (x : Fin n → ℝ)
    (S : Set (Fin n)) {a b : Time} (hab : a < b) :
    MeasurableSpace.comap (constructedInteriorBridgeExterior S a b) inferInstance =
      MeasurableSpace.comap (constructedInteriorLogExterior θ x S a b) inferInstance := by
  rw [show MeasurableSpace.comap (constructedInteriorBridgeExterior S a b) inferInstance =
      MeasurableSpace.comap (interiorBridgeExterior S a b (constructedLogDriverPath n)) inferInstance from
        interiorBridgeErasedRow_comap_eq_exterior S hab]
  apply le_antisymm
  · refine MeasurableSpace.comap_le_comap_of_eq_comp
      (fun e : InteriorBridgeExterior S a b → ℝ => fun q =>
        e q - (x q.val.1 + glLogDrift θ n * (q.val.2 : ℝ)))
      (Measurable.of_eval fun q => (measurable_pi_apply q).sub measurable_const) ?_
    funext ω q
    change constructedLogBrownianDriver n q.val.1 q.val.2 ω =
      (x q.val.1 + glLogDrift θ n * (q.val.2 : ℝ) +
        constructedLogBrownianDriver n q.val.1 q.val.2 ω) -
          (x q.val.1 + glLogDrift θ n * (q.val.2 : ℝ))
    ring
  · refine MeasurableSpace.comap_le_comap_of_eq_comp
      (fun e : InteriorBridgeExterior S a b → ℝ => fun q =>
        (x q.val.1 + glLogDrift θ n * (q.val.2 : ℝ)) + e q)
      (Measurable.of_eval fun q => measurable_const.add (measurable_pi_apply q)) ?_
    rfl

/-- The normalized avoidance probability is positive for almost every
actual exterior under the changed particle law. -/
theorem constructedLogDoobMeasure_interior_bridge_survival_nonzero (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    ∀ᵐ e ∂Q.map X, μ {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H} ≠ 0 := by
  dsimp only
  filter_upwards [constructedLogDoobMeasure_interior_bridge_condDistrib θ x S hab hbH] with e he
  intro hz
  have hzero : ((constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)).restrict
      {r | (e, r) ∈ interiorGLBridgeSurvival θ x.val S a H} = 0 :=
    Measure.restrict_eq_zero.mpr hz
  have hmass := congrArg (fun μ => μ Set.univ) he
  rw [hzero, smul_zero] at hmass
  have hmass' : (1 : ℝ≥0∞) = 0 := by simpa using hmass
  exact one_ne_zero hmass'

/-- Exact finite-block resampling identity for every bounded measurable
entire-row path test. The conditional sigma algebra is the literal exterior
of the logarithmic particle paths. -/
theorem constructedLogDoobMeasure_interior_bridge_condExp (θ : ℝ) (x : StrictY n)
    (S : Set (Fin n)) {a b H : Time} (hab : a < b) (hbH : b ≤ H)
    (f : LogRowPath n → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    Q[fun ω => f (constructedIndependentLogBrownianPath θ x.val ω) |
      MeasurableSpace.comap (constructedInteriorLogExterior θ x.val S a b) inferInstance] =ᵐ[Q]
        fun ω => ∫ r, f (interiorGLBridgeReconstruction θ x.val S a (X ω, r))
          ∂((μ {r | (X ω, r) ∈ interiorGLBridgeSurvival θ x.val S a H})⁻¹ •
            μ.restrict {r | (X ω, r) ∈ interiorGLBridgeSurvival θ x.val S a H}) := by
  let X := constructedInteriorBridgeExterior S a b
  let Y := constructedInteriorBridgeResidual S a b
  let Q := constructedLogDoobMeasure θ x H
  let F : (Fin n → Path ℝ) × (S → Path ℝ) → ℝ :=
    fun q => f (interiorGLBridgeReconstruction θ x.val S a q)
  have hX : Measurable X := measurable_constructedInteriorBridgeExterior S a b
  have hY : Measurable Y := measurable_constructedInteriorBridgeResidual S a b
  have hi : Integrable F (Q.map (fun ω => (X ω, Y ω))) :=
    (integrable_const C).mono' (hf.comp
      (measurable_interiorGLBridgeReconstruction θ x.val S a)).aestronglyMeasurable
        (ae_of_all _ fun q => hC _)
  have h := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hi
  have hc := constructedLogDoobMeasure_interior_bridge_condDistrib θ x S hab hbH
  rw [← constructedInteriorBridgeExterior_comap_eq_logExterior θ x.val S hab]
  filter_upwards [h, ae_of_ae_map hX.aemeasurable hc] with ω hω hcω
  rw [hcω] at hω
  simpa only [F, X, Y, interiorGLBridgeReconstruction_actual θ x.val S a b] using hω

end GLNSpde
