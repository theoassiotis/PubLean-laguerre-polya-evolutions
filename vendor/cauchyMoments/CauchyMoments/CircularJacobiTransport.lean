module
public import CauchyMoments.CircularJacobiMeasure

/-!
# Test-function and integrability transport for the actual circular law

The actual Cayley measure identity transports arbitrary nonnegative tests,
Bochner integrals and integrability to the positive-s Hermitian law. The
weighted complex Haar integral is stated explicitly. The actual circular
law gives full mass to the genuine Cayley chart and its density is positive
Haar-almost everywhere. These statements do not yet identify the source
absolute-tangent/secant observable or assert its circular Hahn moment.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

theorem circularJacobiMeasure_eq_withDensity_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    circularJacobiMeasure s N hs=ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U)) := by
  rw [circularJacobiMeasure,cayleyBaseMeasure_eq_haarProbability N ν]

theorem lintegral_circularJacobiMeasure (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ U,g U ∂circularJacobiMeasure s N hs)=
      ∫⁻ H,g (hermitianCayley H) ∂hermitianCauchyMeasure s N hs := by
  rw [←map_hermitianCauchyMeasure_cayley s N hs]
  exact lintegral_map hg (continuous_hermitianCayley N).measurable

theorem lintegral_circularJacobi_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ U,g U ∂ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U)))=
      ∫⁻ H,g (hermitianCayley H) ∂hermitianCauchyMeasure s N hs := by
  rw [←map_hermitianCauchyMeasure_cayley_haar s N hs ν]
  exact lintegral_map hg (continuous_hermitianCayley N).measurable

theorem integrable_circularJacobiMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (g : Matrix.unitaryGroup (Fin N) ℂ → E) (hg : Measurable g) :
    Integrable g (circularJacobiMeasure s N hs) ↔
      Integrable (fun H => g (hermitianCayley H)) (hermitianCauchyMeasure s N hs) := by
  rw [←map_hermitianCauchyMeasure_cayley s N hs]
  exact integrable_map_measure hg.aestronglyMeasurable (continuous_hermitianCayley N).measurable.aemeasurable

theorem integral_circularJacobiMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (g : Matrix.unitaryGroup (Fin N) ℂ → E) (hg : Measurable g) :
    (∫ U,g U ∂circularJacobiMeasure s N hs)=
      ∫ H,g (hermitianCayley H) ∂hermitianCauchyMeasure s N hs := by
  rw [←map_hermitianCauchyMeasure_cayley s N hs]
  exact integral_map (continuous_hermitianCayley N).measurable.aemeasurable hg.aestronglyMeasurable

theorem integrable_circularJacobi_haar_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (g : Matrix.unitaryGroup (Fin N) ℂ → E) (hg : Measurable g) :
    Integrable g (ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U))) ↔
      Integrable (fun H => g (hermitianCayley H)) (hermitianCauchyMeasure s N hs) := by
  rw [←map_hermitianCauchyMeasure_cayley_haar s N hs ν]
  exact integrable_map_measure hg.aestronglyMeasurable (continuous_hermitianCayley N).measurable.aemeasurable

theorem integral_circularJacobi_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (g : Matrix.unitaryGroup (Fin N) ℂ → E) (hg : Measurable g) :
    (∫ U,g U ∂ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U)))=
      ∫ H,g (hermitianCayley H) ∂hermitianCauchyMeasure s N hs := by
  rw [←map_hermitianCauchyMeasure_cayley_haar s N hs ν]
  exact integral_map (continuous_hermitianCayley N).measurable.aemeasurable hg.aestronglyMeasurable

theorem circularJacobiDensity_pos_on_chart (s : ℝ) (N : ℕ) (hs : 0<s)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (hU : IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ))) :
    0<circularJacobiDensity s N hs U := by
  apply div_pos
  · apply Real.rpow_pos_of_pos
    exact norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU))
  · exact printedCircularNormalizer_pos s N (by linarith)

theorem ae_haarProbability_circularJacobiDensity_pos (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    ∀ᵐ (U : Matrix.unitaryGroup (Fin N) ℂ) ∂ν,0<circularJacobiDensity s N hs U := by
  filter_upwards [ae_haarProbability_cayleyChart N ν] with U hU
  exact circularJacobiDensity_pos_on_chart s N hs U hU

theorem ae_circularJacobiMeasure_chart (s : ℝ) (N : ℕ) (hs : 0<s) :
    ∀ᵐ (U : Matrix.unitaryGroup (Fin N) ℂ) ∂circularJacobiMeasure s N hs,
      IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ)) := by
  rw [←map_hermitianCauchyMeasure_cayley s N hs]
  apply (ae_map_iff (continuous_hermitianCayley N).measurable.aemeasurable
    (isOpen_cayleyUnitaryChart N).measurableSet).mpr
  exact Filter.Eventually.of_forall isUnit_one_add_hermitianCayley

theorem integrable_circularJacobiWeight_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ‖Matrix.det (1+(U:Matrix (Fin N) (Fin N) ℂ))‖^(2*s)) ν := by
  have hi := (integrable_circularJacobiDensity_haar s N hs ν).const_mul (printedCircularNormalizer s N)
  have hG : printedCircularNormalizer s N≠0 := (printedCircularNormalizer_pos s N (by linarith)).ne'
  convert hi using 1
  funext U
  rw [circularJacobiDensity,mul_div_cancel₀ _ hG]

theorem integral_weighted_circularJacobi_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℂ) (hg : Measurable g) :
    (∫ U,(circularJacobiDensity s N hs U:ℂ)*g U ∂ν)=
      ∫ H,g (hermitianCayley H) ∂hermitianCauchyMeasure s N hs := by
  have he := integral_circularJacobi_haar s N hs ν g hg
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_circularJacobiDensity s N hs).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun U => ENNReal.ofReal_lt_top))] at he
  simpa only [ENNReal.toReal_ofReal (circularJacobiDensity_nonneg s N hs _),Complex.real_smul] using he

theorem integrable_weighted_circularJacobi_haar_iff (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℂ) (hg : Measurable g) :
    Integrable (fun U => (circularJacobiDensity s N hs U:ℂ)*g U) ν ↔
      Integrable (fun H => g (hermitianCayley H)) (hermitianCauchyMeasure s N hs) := by
  have he := integrable_circularJacobi_haar_iff s N hs ν g hg
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_circularJacobiDensity s N hs).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun U => ENNReal.ofReal_lt_top))] at he
  simpa only [ENNReal.toReal_ofReal (circularJacobiDensity_nonneg s N hs _),Complex.real_smul] using he

end CauchyMoments
end
