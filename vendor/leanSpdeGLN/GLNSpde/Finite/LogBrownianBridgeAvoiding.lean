module

public import GLNSpde.Finite.LogBrownianBridgeBayesTotal

/-! Conditional bridge laws on the actual changed Brownian sample space.
The survival event is supplied as a measurable event of the endpoint and
centered bridge. No interior-subblock resampling is asserted. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GLNSpde

/-- Restrict to the actual survival event and multiply by an endpoint weight. -/
def endpointWeightedSurvivalMeasure {Ω E A : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) (Y : Ω → A) (S : Set (E × A))
    (w : E → ℝ≥0∞) : Measure Ω :=
  (P.restrict ((fun ω => (X ω, Y ω)) ⁻¹' S)).withDensity (fun ω => w (X ω))

private theorem map_pullback_withDensity {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (J : Ω → D) (hJ : Measurable J) (d : D → ℝ≥0∞) (hd : Measurable d) :
    (P.withDensity (fun ω => d (J ω))).map J = (P.map J).withDensity d := by
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hJ hU, withDensity_apply _ (hU.preimage hJ), withDensity_apply _ hU,
    Measure.restrict_map hJ hU, lintegral_map hd hJ]

/-- The exact joint changed measure in independent endpoint and bridge
coordinates. It follows from the actual original law, not an assumed
conditional distribution. -/
theorem endpointWeightedSurvival_jointLaw {Ω E A : Type} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → A} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (S : Set (E × A)) (hS : MeasurableSet S)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    (endpointWeightedSurvivalMeasure P X Y S w).map (fun ω => (X ω, Y ω)) =
      ((P.map X).prod (P.map Y)).withDensity (fun q => w q.1 * S.indicator 1 q) := by
  let J : Ω → E × A := fun ω => (X ω, Y ω)
  have hJ : Measurable J := hX.prodMk hY
  have hD : Measurable (fun q : E × A => w q.1) := hw.comp measurable_fst
  change ((P.restrict (J ⁻¹' S)).withDensity (fun ω => (fun q : E × A => w q.1) (J ω))).map J = _
  rw [map_pullback_withDensity _ J hJ _ hD, ← Measure.restrict_map hJ hS,
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, ← withDensity_indicator hS]
  apply withDensity_congr_ae
  apply ae_of_all
  intro q
  by_cases hq : q ∈ S <;> simp [hq]

/-- Bayes' formula for the actual changed sample-space law. The endpoint-only
weight cancels, and the centered bridge is conditioned on its actual
endpoint-dependent survival event. Zero-survival endpoint sections have zero
changed marginal mass. -/
theorem endpointWeightedSurvival_condDistrib {Ω E A : Type} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → A}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (S : Set (E × A)) (hS : MeasurableSet S) (w : E → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (endpointWeightedSurvivalMeasure P X Y S w)] :
    condDistrib Y X (endpointWeightedSurvivalMeasure P X Y S w)
      =ᵐ[(endpointWeightedSurvivalMeasure P X Y S w).map X]
        (fun y => ((P.map Y) {p | (y, p) ∈ S})⁻¹ • (P.map Y).restrict {p | (y, p) ∈ S}) := by
  let Q := endpointWeightedSurvivalMeasure P X Y S w
  let ν := P.map X
  let μ := P.map Y
  let f : E × A → ℝ≥0∞ := S.indicator 1
  let J : Ω → E × A := fun ω => (X ω, Y ω)
  have hJ : Measurable J := hX.prodMk hY
  have hJoint : Q.map J = (ν.prod μ).withDensity (fun q => w q.1 * f q) :=
    endpointWeightedSurvival_jointLaw hX hY hind S hS w hw
  have hf : Measurable f := measurable_const.indicator hS
  have hbound : ∀ q, f q ≤ 1 := by
    intro q
    by_cases hq : q ∈ S <;> simp [f, hq]
  have : IsFiniteMeasure ((ν.prod μ).withDensity (fun q => w q.1 * f q)) := by
    rw [← hJoint]
    infer_instance
  have hc := endpointWeightedBridge_total_condDistrib ν μ hf hbound w hw
  have hfactor := endpointWeightedBridge_total_factorization ν μ hf hbound w hw
  let := totalAvoidingBridgeKernel_isMarkov μ hf hbound
  have hEnd : Q.map X = ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y) := by
    have h := congrArg Measure.fst hJoint
    rw [Measure.fst_map_prodMk hX hY, hfactor, Measure.fst_compProd] at h
    exact h
  have hc' : condDistrib Prod.snd Prod.fst (Q.map J) =ᵐ[Q.map X]
      avoidingBridgeKernel μ f := by
    simpa only [hJoint, hEnd] using hc
  have hmap := condDistrib_map (ν := Q) (f := J)
    measurable_fst.aemeasurable measurable_snd.aemeasurable hJ.aemeasurable
  change condDistrib Prod.snd Prod.fst (Q.map J) =ᵐ[Q.map X] condDistrib Y X Q at hmap
  filter_upwards [hc', hmap] with y hcy hmy
  exact hmy.symm.trans (hcy.trans (avoidingBridgeKernel_indicator μ S hS y))

/-- Full-row Brownian avoiding-bridge conditional law on its original
Brownian probability space, after a measurable endpoint reweighting. -/
theorem brownianBridgeVector_survival_condDistrib {ι Ω : Type} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → Draft.Path ℝ} (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (hBm : ∀ i, Measurable (B i)) {T : Draft.Time} (hT : T ≠ 0)
    (S : Set ((ι → ℝ) × (ι → Draft.Path ℝ))) (hS : MeasurableSet S)
    (w : (ι → ℝ) → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure (endpointWeightedSurvivalMeasure P (fun ω i => B i ω T)
      (fun ω i => brownianBridgeResidualPath T (B i) ω) S w)] :
    let Q := endpointWeightedSurvivalMeasure P (fun ω i => B i ω T)
      (fun ω i => brownianBridgeResidualPath T (B i) ω) S w
    let μ := P.map (fun ω i => brownianBridgeResidualPath T (B i) ω)
    condDistrib (fun ω i => brownianBridgeResidualPath T (B i) ω) (fun ω i => B i ω T) Q
      =ᵐ[Q.map (fun ω i => B i ω T)]
        (fun y => (μ {p | (y, p) ∈ S})⁻¹ • μ.restrict {p | (y, p) ∈ S}) := by
  dsimp only
  exact endpointWeightedSurvival_condDistrib
    (X := fun ω i => B i ω T)
    (Y := fun ω i => brownianBridgeResidualPath T (B i) ω)
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval T).comp (hBm i))
    (Measurable.of_eval fun i => measurable_brownianBridgeResidualPath T (hBm i))
    (brownianBridgeVectorPath_indep_endpoint hB hpaths hT).symm S hS w hw

end GLNSpde
