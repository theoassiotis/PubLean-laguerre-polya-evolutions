module

public import GLNSpde.Finite.LogBrownianBridgeBayes

/-! Bayes normalization on the entire endpoint space. Zero-survival endpoints
have zero changed marginal mass. A reference probability supplies the total
kernel there, so the conditional-law statement needs no positivity premise. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GLNSpde
variable {E A : Type} [MeasurableSpace E] [MeasurableSpace A]

/-- A total normalized bridge kernel. At zero survival mass its value is the
reference bridge probability, which has zero endpoint marginal weight. -/
def totalAvoidingBridgeKernel (μ : Measure A) [IsProbabilityMeasure μ]
    (f : E × A → ℝ≥0∞) : Kernel E A :=
  (Kernel.const E μ).withDensity (fun y p =>
    if bridgeSurvivalMass μ f y = 0 then 1 else f (y, p) / bridgeSurvivalMass μ f y)

theorem measurable_totalAvoidingBridgeDensity (μ : Measure A) [IsProbabilityMeasure μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (fun y p =>
      if bridgeSurvivalMass μ f y = 0 then 1 else f (y, p) / bridgeSurvivalMass μ f y)) := by
  apply Measurable.ite
  · exact measurableSet_eq_fun ((measurable_bridgeSurvivalMass μ hf).comp measurable_fst) measurable_const
  · exact measurable_const
  · exact measurable_avoidingBridgeDensity μ hf

theorem totalAvoidingBridgeKernel_isMarkov (μ : Measure A) [IsProbabilityMeasure μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) (hbound : ∀ q, f q ≤ 1) :
    IsMarkovKernel (totalAvoidingBridgeKernel μ f) := by
  constructor
  intro y
  constructor
  rw [totalAvoidingBridgeKernel, Kernel.withDensity_apply' _ (measurable_totalAvoidingBridgeDensity μ hf),
    Kernel.const_apply, Measure.restrict_univ]
  by_cases hz : bridgeSurvivalMass μ f y = 0
  · simp only [hz]
    simp
  · simp only [ite_eq_right hz, div_eq_mul_inv]
    have hfy : Measurable (fun p => f (y, p)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hfy]
    exact ENNReal.mul_inv_cancel hz (bridgeSurvivalMass_ne_top_of_le_one μ hbound y)

/-- Bayes factorization on the entire endpoint carrier, including endpoints
where the actual survival probability vanishes. -/
theorem endpointWeightedBridge_total_factorization
    (ν : Measure E) [SFinite ν] (μ : Measure A) [IsProbabilityMeasure μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) (hbound : ∀ q, f q ≤ 1)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    (ν.prod μ).withDensity (fun q => w q.1 * f q) =
      (ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y)) ⊗ₘ totalAvoidingBridgeKernel μ f := by
  let := totalAvoidingBridgeKernel_isMarkov μ hf hbound
  let : IsSFiniteKernel ((Kernel.const E μ).withDensity (fun y p =>
      if bridgeSurvivalMass μ f y = 0 then 1 else f (y, p) / bridgeSurvivalMass μ f y)) := by
    change IsSFiniteKernel (totalAvoidingBridgeKernel μ f)
    infer_instance
  have hW : Measurable (fun y => w y * bridgeSurvivalMass μ f y) :=
    hw.mul (measurable_bridgeSurvivalMass μ hf)
  rw [totalAvoidingBridgeKernel, Measure.withDensity_compProd_withDensity
    (κ := Kernel.const E μ) hW (measurable_totalAvoidingBridgeDensity μ hf), Measure.compProd_const]
  apply withDensity_congr_ae
  have hleft : Measurable (fun q : E × A => w q.1 * f q) :=
    (hw.comp measurable_fst).mul hf
  have hright : Measurable (fun q : E × A => (w q.1 * bridgeSurvivalMass μ f q.1) *
      (if bridgeSurvivalMass μ f q.1 = 0 then 1 else f q / bridgeSurvivalMass μ f q.1)) :=
    (hW.comp measurable_fst).mul (measurable_totalAvoidingBridgeDensity μ hf)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hleft hright)).mpr
  apply ae_of_all
  intro y
  by_cases hz : bridgeSurvivalMass μ f y = 0
  · have hfy : Measurable (fun p => f (y, p)) := hf.comp (measurable_const.prodMk measurable_id)
    have hzero : (fun p => f (y, p)) =ᵐ[μ] 0 := (lintegral_eq_zero_iff hfy).mp hz
    filter_upwards [hzero] with p hp
    simp only [hp, Pi.zero_apply, hz, mul_zero, zero_mul]
  · apply ae_of_all
    intro p
    rw [ite_eq_right hz, mul_assoc,
      ENNReal.mul_div_cancel hz (bridgeSurvivalMass_ne_top_of_le_one μ hbound y)]

/-- Zero-survival endpoints have zero mass under the changed endpoint law. -/
theorem endpointWeightedBridge_ae_positive_survival
    (ν : Measure E) (μ : Measure A) [SFinite μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) (w : E → ℝ≥0∞) (hw : Measurable w) :
    ∀ᵐ y ∂ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y), bridgeSurvivalMass μ f y ≠ 0 := by
  have hW : Measurable (fun y => w y * bridgeSurvivalMass μ f y) :=
    hw.mul (measurable_bridgeSurvivalMass μ hf)
  rw [ae_withDensity_iff hW]
  apply ae_of_all
  intro y hy hz
  exact hy (by rw [hz, mul_zero])

/-- The actual conditional bridge law is normalized by survival on every
endpoint with nonzero changed marginal mass. No global positivity hypothesis
on the reference endpoint carrier is needed. -/
theorem endpointWeightedBridge_total_condDistrib [StandardBorelSpace A] [Nonempty A]
    (ν : Measure E) [SFinite ν] (μ : Measure A) [IsProbabilityMeasure μ]
    {f : E × A → ℝ≥0∞} (hf : Measurable f) (hbound : ∀ q, f q ≤ 1)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    [IsFiniteMeasure ((ν.prod μ).withDensity (fun q => w q.1 * f q))] :
    condDistrib Prod.snd Prod.fst ((ν.prod μ).withDensity (fun q => w q.1 * f q))
      =ᵐ[ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y)] avoidingBridgeKernel μ f := by
  let Q := (ν.prod μ).withDensity (fun q => w q.1 * f q)
  let R := ν.withDensity (fun y => w y * bridgeSurvivalMass μ f y)
  let := totalAvoidingBridgeKernel_isMarkov μ hf hbound
  have hfactor : Q = R ⊗ₘ totalAvoidingBridgeKernel μ f :=
    endpointWeightedBridge_total_factorization ν μ hf hbound w hw
  have hfst : Q.map Prod.fst = R := by
    change Q.fst = R
    rw [hfactor, Measure.fst_compProd]
  have he : Q.map (fun q : E × A => (q.1, q.2)) = Q := by
    change Q.map id = Q
    exact Measure.map_id
  have hc := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := Q) measurable_fst measurable_snd (κ := totalAvoidingBridgeKernel μ f) (by
      rw [he, hfst]
      exact hfactor)
  rw [hfst] at hc
  filter_upwards [hc, endpointWeightedBridge_ae_positive_survival ν μ hf w hw] with y hy hpos
  rw [hy, totalAvoidingBridgeKernel, avoidingBridgeKernel,
    Kernel.withDensity_apply _ (measurable_totalAvoidingBridgeDensity μ hf),
    Kernel.withDensity_apply _ (measurable_avoidingBridgeDensity μ hf)]
  congr 1
  funext p
  exact ite_eq_right hpos

end GLNSpde
