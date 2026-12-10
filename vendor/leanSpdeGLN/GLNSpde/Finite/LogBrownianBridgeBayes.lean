module

public import GLNSpde.Finite.LogBrownianBridgeConditional
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Bayes normalization for full-row avoiding bridge laws. A weight
that depends only on the endpoint changes its marginal and cancels from
the conditional bridge. Positivity of survival is an explicit input. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GLNSpde

variable {E A : Type} [MeasurableSpace E] [MeasurableSpace A]

/-- The reference bridge mass of the endpoint-dependent survival density. -/
def bridgeSurvivalMass (μ : Measure A) (f : E × A → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  ∫⁻ p, f (y, p) ∂μ

theorem measurable_bridgeSurvivalMass (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) : Measurable (bridgeSurvivalMass μ f) :=
  hf.lintegral_prod_right'

/-- Normalize the bridge by its actual survival mass at the specified
endpoint. The live endpoint carrier supplies positive finite mass. -/
def avoidingBridgeKernel (μ : Measure A) [SFinite μ] (f : E × A → ℝ≥0∞) : Kernel E A :=
  (Kernel.const E μ).withDensity (fun y p => f (y, p) / bridgeSurvivalMass μ f y)

theorem measurable_avoidingBridgeDensity (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (fun y p => f (y, p) / bridgeSurvivalMass μ f y)) :=
  hf.div ((measurable_bridgeSurvivalMass μ hf).comp measurable_fst)

theorem avoidingBridgeKernel_isMarkov (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ y, bridgeSurvivalMass μ f y ≠ 0)
    (hfin : ∀ y, bridgeSurvivalMass μ f y ≠ ∞) :
    IsMarkovKernel (avoidingBridgeKernel μ f) := by
  constructor
  intro y
  constructor
  rw [avoidingBridgeKernel, Kernel.withDensity_apply' _ (measurable_avoidingBridgeDensity μ hf),
    Kernel.const_apply, Measure.restrict_univ]
  change (∫⁻ p, f (y, p) / bridgeSurvivalMass μ f y ∂μ) = 1
  simp only [div_eq_mul_inv]
  have hfy : Measurable (fun p => f (y, p)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hfy]
  exact ENNReal.mul_inv_cancel (hpos y) (hfin y)

omit [MeasurableSpace E] in
/-- A bridge survival event has finite mass under every reference bridge
probability. This applies to an indicator bounded by one. -/
theorem bridgeSurvivalMass_ne_top_of_le_one (μ : Measure A) [IsProbabilityMeasure μ]
    {f : E × A → ℝ≥0∞} (hbound : ∀ q, f q ≤ 1) (y : E) :
    bridgeSurvivalMass μ f y ≠ ∞ := by
  have h : bridgeSurvivalMass μ f y ≤ 1 := by
    calc
      _ ≤ ∫⁻ _p : A, 1 ∂μ := lintegral_mono fun p => hbound (y, p)
      _ = 1 := by simp
  exact ne_of_lt (h.trans_lt ENNReal.one_lt_top)

/-- Exact Bayes factorization of a surviving bridge and its endpoint.
The endpoint-only weight is absent from the normalized bridge kernel. -/
theorem endpointWeightedBridge_factorization
    (ν : Measure E) [SFinite ν] (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ y, bridgeSurvivalMass μ f y ≠ 0)
    (hfin : ∀ y, bridgeSurvivalMass μ f y ≠ ∞)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    (ν.prod μ).withDensity (fun q => w q.1 * f q) =
      (ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y)) ⊗ₘ avoidingBridgeKernel μ f := by
  let := avoidingBridgeKernel_isMarkov μ hf hpos hfin
  let : IsSFiniteKernel ((Kernel.const E μ).withDensity
      (fun y p => f (y, p) / bridgeSurvivalMass μ f y)) := by
    change IsSFiniteKernel (avoidingBridgeKernel μ f)
    infer_instance
  have hW : Measurable (fun y => w y * bridgeSurvivalMass μ f y) :=
    hw.mul (measurable_bridgeSurvivalMass μ hf)
  rw [avoidingBridgeKernel, Measure.withDensity_compProd_withDensity
    (κ := Kernel.const E μ) hW (measurable_avoidingBridgeDensity μ hf), Measure.compProd_const]
  apply withDensity_congr_ae
  apply ae_of_all
  intro q
  change w q.1 * f q = (w q.1 * bridgeSurvivalMass μ f q.1) *
    (f q / bridgeSurvivalMass μ f q.1)
  rw [mul_assoc, ENNReal.mul_div_cancel (hpos q.1) (hfin q.1)]

/-- The corresponding endpoint marginal is the reference endpoint measure
weighted by the endpoint factor and the exact bridge survival probability. -/
theorem endpointWeightedBridge_fst
    (ν : Measure E) [SFinite ν] (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ y, bridgeSurvivalMass μ f y ≠ 0)
    (hfin : ∀ y, bridgeSurvivalMass μ f y ≠ ∞)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    ((ν.prod μ).withDensity (fun q => w q.1 * f q)).fst =
      ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y) := by
  let := avoidingBridgeKernel_isMarkov μ hf hpos hfin
  rw [endpointWeightedBridge_factorization ν μ hf hpos hfin w hw, Measure.fst_compProd]

/-- The actual regular conditional bridge distribution under the surviving
endpoint-weighted measure is precisely its normalized avoiding law. -/
theorem endpointWeightedBridge_condDistrib [StandardBorelSpace A] [Nonempty A]
    (ν : Measure E) [SFinite ν] (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ y, bridgeSurvivalMass μ f y ≠ 0)
    (hfin : ∀ y, bridgeSurvivalMass μ f y ≠ ∞)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure ((ν.prod μ).withDensity (fun q => w q.1 * f q))] :
    condDistrib Prod.snd Prod.fst ((ν.prod μ).withDensity (fun q => w q.1 * f q))
      =ᵐ[ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y)] avoidingBridgeKernel μ f := by
  let Q := (ν.prod μ).withDensity (fun q => w q.1 * f q)
  let R := ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y)
  let := avoidingBridgeKernel_isMarkov μ hf hpos hfin
  have hfactor : Q = R ⊗ₘ avoidingBridgeKernel μ f :=
    endpointWeightedBridge_factorization ν μ hf hpos hfin w hw
  have hfst : Q.map Prod.fst = R := endpointWeightedBridge_fst ν μ hf hpos hfin w hw
  have he : Q.map (fun q : E × A => (q.1, q.2)) = Q := by
    change Q.map id = Q
    exact Measure.map_id
  have hc := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := Q) measurable_fst measurable_snd (κ := avoidingBridgeKernel μ f) (by
      rw [he, hfst]
      exact hfactor)
  rwa [hfst] at hc

/-- The survival mass of an actual bridge avoidance event is exactly the
reference probability of its endpoint section. -/
theorem bridgeSurvivalMass_indicator (μ : Measure A) (S : Set (E × A))
    (hS : MeasurableSet S) (y : E) :
    bridgeSurvivalMass μ (S.indicator 1) y = μ {p | (y, p) ∈ S} := by
  have hSy : MeasurableSet {p : A | (y, p) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have hfun : (fun p : A => S.indicator (1 : E × A → ℝ≥0∞) (y, p)) =
      ({p : A | (y, p) ∈ S}).indicator (1 : A → ℝ≥0∞) := by
    funext p
    by_cases hp : (y, p) ∈ S <;> simp [hp]
  unfold bridgeSurvivalMass
  rw [hfun, lintegral_indicator_one hSy]

/-- The normalized survival kernel is precisely the reference bridge law
restricted to the actual avoidance event and divided by its probability. -/
theorem avoidingBridgeKernel_indicator (μ : Measure A) [SFinite μ] (S : Set (E × A))
    (hS : MeasurableSet S) (y : E) :
    avoidingBridgeKernel μ (S.indicator 1) y =
      (μ {p | (y, p) ∈ S})⁻¹ • μ.restrict {p | (y, p) ∈ S} := by
  have hf : Measurable (S.indicator (1 : E × A → ℝ≥0∞)) := measurable_const.indicator hS
  rw [avoidingBridgeKernel, Kernel.withDensity_apply _ (measurable_avoidingBridgeDensity μ hf),
    Kernel.const_apply, bridgeSurvivalMass_indicator μ S hS y]
  have hSy : MeasurableSet {p : A | (y, p) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have hfun : (fun p : A => S.indicator (1 : E × A → ℝ≥0∞) (y, p) /
      μ {p | (y, p) ∈ S}) = ({p : A | (y, p) ∈ S}).indicator
        (fun _ : A => (μ {p | (y, p) ∈ S})⁻¹) := by
    funext p
    by_cases hp : (y, p) ∈ S <;> simp [hp, div_eq_mul_inv]
  rw [hfun, withDensity_indicator hSy, withDensity_const]

/-- Exact conditional avoiding-bridge law after any endpoint-only
reweighting. The reference bridge is conditioned on the actual event.
Positive survival on the endpoint carrier remains explicit. -/
theorem endpointWeightedAvoidance_condDistrib [StandardBorelSpace A] [Nonempty A]
    (ν : Measure E) [SFinite ν] (μ : Measure A) [IsProbabilityMeasure μ]
    (S : Set (E × A)) (hS : MeasurableSet S)
    (hpos : ∀ y, μ {p | (y, p) ∈ S} ≠ 0)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure ((ν.prod μ).withDensity (fun q => w q.1 * S.indicator 1 q))] :
    condDistrib Prod.snd Prod.fst ((ν.prod μ).withDensity (fun q => w q.1 * S.indicator 1 q))
      =ᵐ[ν.withDensity (fun y => w y * μ {p | (y, p) ∈ S})]
        (fun y => (μ {p | (y, p) ∈ S})⁻¹ • μ.restrict {p | (y, p) ∈ S}) := by
  have hf : Measurable (S.indicator (1 : E × A → ℝ≥0∞)) := measurable_const.indicator hS
  have hp : ∀ y, bridgeSurvivalMass μ (S.indicator 1) y ≠ 0 := by
    intro y
    rw [bridgeSurvivalMass_indicator μ S hS]
    exact hpos y
  have hbound : ∀ q, S.indicator (1 : E × A → ℝ≥0∞) q ≤ 1 := by
    intro q
    by_cases hq : q ∈ S <;> simp [hq]
  have h := endpointWeightedBridge_condDistrib ν μ hf hp
    (bridgeSurvivalMass_ne_top_of_le_one μ hbound) w hw
  simp_rw [bridgeSurvivalMass_indicator μ S hS] at h
  filter_upwards [h] with y hy
  exact hy.trans (avoidingBridgeKernel_indicator μ S hS y)

end GLNSpde
