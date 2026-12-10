module

public import GLNSpde.Finite.LogBrownianBridgeAvoiding
public import GLNSpde.Finite.LogDoobGlobalLaw

/-! The one-window full-row avoiding bridge under the actual finite-horizon
logarithmic Vandermonde Doob law. This does not assert interior-subblock
resampling. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped ENNReal NNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- Continuous paths of the actual independent Brownian log drivers. -/
def constructedLogDriverPath (n : ℕ) (i : Fin n) : ConstructedLogBrownianSpace n → Path ℝ :=
  fun ω => ⟨fun t => constructedLogBrownianDriver n i t ω,
    constructedLogBrownianDriver_continuous n i ω⟩

theorem measurable_constructedLogDriverPath (n : ℕ) (i : Fin n) :
    Measurable (constructedLogDriverPath n i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((constructedLogBrownianDriver_adapted n i t).mono
    ((constructedLogBrownianFiltration n).le t)).measurable

theorem constructedLogDriverPath_independent (n : ℕ) :
    iIndepFun (constructedLogDriverPath n) (constructedLogBrownianMeasure n) := by
  change iIndep (fun i => MeasurableSpace.comap (constructedLogDriverPath n i) inferInstance) _
  apply iIndep_of_iIndep_of_le (constructedLogBrownianDriver_independent n)
  intro i
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : Time → ℝ => p t) (measurable_pi_apply t) rfl

/-- The residual finite family, whose reference law is a product of centered
Brownian bridge probabilities. -/
def constructedLogBridgeResidual (T : Time) :
    ConstructedLogBrownianSpace n → Fin n → Path ℝ :=
  fun ω i => brownianBridgeResidualPath T (constructedLogDriverPath n i) ω

theorem measurable_constructedLogBridgeResidual (T : Time) :
    Measurable (constructedLogBridgeResidual (n := n) T) :=
  Measurable.of_eval fun i =>
    measurable_brownianBridgeResidualPath T (measurable_constructedLogDriverPath n i)

/-- Affine interpolation of specified logarithmic endpoints, plus an entire
centered bridge family. The affine part is clipped after the window endpoint. -/
def logBridgeRowPath (x : Fin n → ℝ) (T : Time)
    (q : (Fin n → ℝ) × (Fin n → Path ℝ)) : LogRowPath n :=
  ⟨fun t i => x i + ((min t T : Time) : ℝ) / (T : ℝ) * (q.1 i - x i) + q.2 i t,
    continuous_pi fun i =>
      (continuous_const.add (((NNReal.continuous_coe.comp
        (continuous_id.min continuous_const)).div_const _).mul continuous_const)).add
        (q.2 i).continuous⟩

theorem measurable_logBridgeRowPath (x : Fin n → ℝ) (T : Time) :
    Measurable (logBridgeRowPath x T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  exact (measurable_const.add (measurable_const.mul
    (((measurable_pi_apply i).comp measurable_fst).sub measurable_const))).add
      ((ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_snd))

/-- Actual nonintersection event of the endpoint-reconstructed full row. -/
def logBridgeAvoidance (x : Fin n → ℝ) (T : Time) :
    Set ((Fin n → ℝ) × (Fin n → Path ℝ)) :=
  {q | ∀ t : Time, t ≤ T → StrictMono (logBridgeRowPath x T q t)}

theorem measurableSet_logBridgeAvoidance (x : Fin n → ℝ) (T : Time) :
    MeasurableSet (logBridgeAvoidance x T) :=
  (measurableSet_strictOrderedPathWindow T).preimage (measurable_logBridgeRowPath x T)

theorem logBridgeRowPath_actual (θ : ℝ) (x : Fin n → ℝ) {T : Time} (hT : T ≠ 0)
    (ω : ConstructedLogBrownianSpace n) (t : Time) (ht : t ≤ T) :
    logBridgeRowPath x T (constructedIndependentLogBrownian θ x T ω,
      constructedLogBridgeResidual T ω) t = constructedIndependentLogBrownian θ x t ω := by
  funext i
  change x i + ((min t T : Time) : ℝ) / (T : ℝ) *
      ((x i + glLogDrift θ n * (T : ℝ) + constructedLogBrownianDriver n i T ω) - x i) +
      brownianBridgeResidual T (constructedLogDriverPath n i) t ω = _
  rw [min_eq_left ht]
  exact (logBrownian_eq_affine_endpoint_residual hT (constructedLogDriverPath n i) ω t ht
    (x i) (glLogDrift θ n)).symm

theorem logBridgeAvoidance_actual (θ : ℝ) (x : StrictY n) {T : Time} (hT : T ≠ 0) :
    (fun ω => (constructedIndependentLogBrownian θ x.val T ω,
      constructedLogBridgeResidual T ω)) ⁻¹' logBridgeAvoidance x.val T =
      (collisionEvent (constructedIndependentLogBrownian θ x.val) T)ᶜ := by
  ext ω
  change (∀ t : Time, t ≤ T → StrictMono (logBridgeRowPath x.val T
      (constructedIndependentLogBrownian θ x.val T ω, constructedLogBridgeResidual T ω) t)) ↔ _
  constructor
  · intro hs ⟨t, ht, hbad⟩
    have he := hs t ht
    rw [logBridgeRowPath_actual θ x.val hT ω t ht] at he
    exact hbad he.injective
  · intro hs t ht
    rw [logBridgeRowPath_actual θ x.val hT ω t ht]
    apply strictMono_of_no_collision _ (constructedIndependentLogBrownian_continuous θ x.val ω)
      (by rw [constructedIndependentLogBrownian_zero]; exact x.property) t
    intro s hsT
    by_contra hbad
    exact hs ⟨s, hsT.trans ht, hbad⟩

/-- Endpoint conditioning removes the Vandermonde endpoint factor exactly.
The actual full-row log bridge under the Doob law is the product centered
bridge law restricted to strict nonintersection, divided by its probability.
The formula holds almost everywhere for the actual endpoint law, so no
extra positivity assumption is imposed at impossible endpoints. -/
theorem constructedLogDoobMeasure_bridge_condDistrib (θ : ℝ) (x : StrictY n)
    {T : Time} (hT : T ≠ 0) :
    let Q := constructedLogDoobMeasure θ x T
    let μ := (constructedLogBrownianMeasure n).map (constructedLogBridgeResidual (n := n) T)
    condDistrib (constructedLogBridgeResidual (n := n) T)
      (constructedIndependentLogBrownian θ x.val T) Q
      =ᵐ[Q.map (constructedIndependentLogBrownian θ x.val T)]
        (fun y => (μ {p | (y, p) ∈ logBridgeAvoidance x.val T})⁻¹ •
          μ.restrict {p | (y, p) ∈ logBridgeAvoidance x.val T}) := by
  let X := constructedIndependentLogBrownian θ x.val T
  let Y := constructedLogBridgeResidual (n := n) T
  have hX : Measurable X := ((constructedIndependentLogBrownian_adapted θ x.val T).mono
    ((constructedLogBrownianFiltration n).le T)).measurable
  have hY : Measurable Y := measurable_constructedLogBridgeResidual T
  have hind : IndepFun X Y (constructedLogBrownianMeasure n) := by
    have h := (brownianBridgeVectorPath_indep_endpoint
      (fun i => constructedLogBrownianDriver_brownian n i)
      (constructedLogDriverPath_independent n) hT).symm
    exact h.comp
      (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)) measurable_id
  have hQ : endpointWeightedSurvivalMeasure (constructedLogBrownianMeasure n) X Y
      (logBridgeAvoidance x.val T) (glLogDoobWeight θ T x.val) = constructedLogDoobMeasure θ x T := by
    unfold endpointWeightedSurvivalMeasure constructedLogDoobMeasure glLogDoobPathMeasure
    rw [logBridgeAvoidance_actual θ x hT]
  have : IsFiniteMeasure (endpointWeightedSurvivalMeasure (constructedLogBrownianMeasure n) X Y
      (logBridgeAvoidance x.val T) (glLogDoobWeight θ T x.val)) := by
    rw [hQ]
    infer_instance
  have hc := endpointWeightedSurvival_condDistrib hX hY hind
    (logBridgeAvoidance x.val T) (measurableSet_logBridgeAvoidance x.val T)
    (glLogDoobWeight θ T x.val) (measurable_glLogDoobWeight θ T x.val)
  simpa only [hQ] using hc

/-- The reference full-row bridge in the preceding formula is exactly a
product of the centered scalar Brownian bridge laws. -/
theorem constructedLogBridgeResidual_map (T : Time) :
    (constructedLogBrownianMeasure n).map (constructedLogBridgeResidual (n := n) T) =
      Measure.pi (fun i => (constructedLogBrownianMeasure n).map
        (brownianBridgeResidualPath T (constructedLogDriverPath n i))) := by
  exact (brownianBridgeVectorPath_independent (constructedLogDriverPath_independent n) T).map_fun_eq_pi_map
    (fun i => (measurable_brownianBridgeResidualPath T (measurable_constructedLogDriverPath n i)).aemeasurable)

/-- Endpoint and residual reconstruct the entire actual stopped log path. -/
theorem logBridgeRowPath_actual_stopped (θ : ℝ) (x : Fin n → ℝ) {T : Time} (hT : T ≠ 0)
    (ω : ConstructedLogBrownianSpace n) :
    logBridgeRowPath x T (constructedIndependentLogBrownian θ x T ω,
      constructedLogBridgeResidual T ω) = constructedLogStoppedPath θ x T ω := by
  ext t i
  change x i + ((min t T : Time) : ℝ) / (T : ℝ) *
      ((x i + glLogDrift θ n * (T : ℝ) + constructedLogBrownianDriver n i T ω) - x i) +
      (constructedLogBrownianDriver n i (min t T) ω -
        ((min t T : Time) : ℝ) / (T : ℝ) * constructedLogBrownianDriver n i T ω) =
    x i + glLogDrift θ n * ((min t T : Time) : ℝ) +
      constructedLogBrownianDriver n i (min t T) ω
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  field_simp [hT']
  ring

/-- Exact one-window conditional expectation for every bounded measurable
full-row path test under the actual Doob law. This displays the affine
nonintersecting Brownian bridge reconstruction, rather than only its
centered residual coordinates. -/
theorem constructedLogDoobMeasure_bridge_condExp (θ : ℝ) (x : StrictY n)
    {T : Time} (hT : T ≠ 0) (f : LogRowPath n → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    let Q := constructedLogDoobMeasure θ x T
    let μ := (constructedLogBrownianMeasure n).map (constructedLogBridgeResidual (n := n) T)
    Q[fun ω => f (constructedLogStoppedPath θ x.val T ω) |
      MeasurableSpace.comap (constructedIndependentLogBrownian θ x.val T) inferInstance]
      =ᵐ[Q] fun ω => ∫ r, f (logBridgeRowPath x.val T
          (constructedIndependentLogBrownian θ x.val T ω, r))
        ∂((μ {r | (constructedIndependentLogBrownian θ x.val T ω, r) ∈
            logBridgeAvoidance x.val T})⁻¹ •
          μ.restrict {r | (constructedIndependentLogBrownian θ x.val T ω, r) ∈
            logBridgeAvoidance x.val T}) := by
  let Q := constructedLogDoobMeasure θ x T
  let X := constructedIndependentLogBrownian θ x.val T
  let Y := constructedLogBridgeResidual (n := n) T
  let F : (Fin n → ℝ) × (Fin n → Path ℝ) → ℝ := fun q => f (logBridgeRowPath x.val T q)
  have hX : Measurable X := ((constructedIndependentLogBrownian_adapted θ x.val T).mono
    ((constructedLogBrownianFiltration n).le T)).measurable
  have hY : Measurable Y := measurable_constructedLogBridgeResidual T
  have hi : Integrable F (Q.map (fun ω => (X ω, Y ω))) :=
    (integrable_const C).mono' (hf.comp (measurable_logBridgeRowPath x.val T)).aestronglyMeasurable
      (ae_of_all _ fun _q => hC _)
  have h := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hi
  have hc := constructedLogDoobMeasure_bridge_condDistrib θ x hT
  filter_upwards [h, ae_of_ae_map hX.aemeasurable hc] with ω hω hcω
  rw [hcω] at hω
  simpa only [F, X, Y, logBridgeRowPath_actual_stopped θ x.val hT] using hω

end GLNSpde
