module
public import CauchyMoments.CircularJacobiTransport
public import CauchyMoments.CayleyTopology

/-! The genuine full-probability circular-Jacobi chart and actual Cayley integral transport. -/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

/-- The restriction of the actual Haar-relative circular law to its full-mass
Cayley chart, with no chosen values at the singular chart complement. -/
@[expose] def circularJacobiChartMeasure (s : ℝ) (N : ℕ) (hs : 0<s) : Measure (CayleyUnitaryChart N) :=
  (circularJacobiMeasure s N hs).comap (Subtype.val : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ)

theorem map_circularJacobiChartMeasure_subtype (s : ℝ) (N : ℕ) (hs : 0<s) :
    Measure.map (Subtype.val : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ)
      (circularJacobiChartMeasure s N hs)=circularJacobiMeasure s N hs := by
  let i : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (isOpen_cayleyUnitaryChart N).measurableSet
  have hm := hi.map_comap (circularJacobiMeasure s N hs)
  have hfull : ∀ᵐ (U : Matrix.unitaryGroup (Fin N) ℂ) ∂circularJacobiMeasure s N hs,U∈Set.range i := by
    filter_upwards [ae_circularJacobiMeasure_chart s N hs] with U hU
    exact ⟨⟨U,hU⟩,rfl⟩
  exact hm.trans (Measure.restrict_eq_self_of_ae_mem hfull)

theorem map_hermitianCauchyMeasure_cayleyChart (s : ℝ) (N : ℕ) (hs : 0<s) :
    Measure.map hermitianCayleyChart (hermitianCauchyMeasure s N hs)=circularJacobiChartMeasure s N hs := by
  let i : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (isOpen_cayleyUnitaryChart N).measurableSet
  apply hi.map_injective
  rw [map_circularJacobiChartMeasure_subtype]
  have he := Measure.map_map (f := hermitianCayleyChart) (g := i) hi.measurable
    (continuous_hermitianCayleyChart N).measurable (μ := hermitianCauchyMeasure s N hs)
  exact he.trans (map_hermitianCauchyMeasure_cayley s N hs)

instance circularJacobiChartMeasure_isProbabilityMeasure (s : ℝ) (N : ℕ) (hs : 0<s) :
    IsProbabilityMeasure (circularJacobiChartMeasure s N hs) := by
  rw [←map_hermitianCauchyMeasure_cayleyChart s N hs]
  infer_instance

theorem lintegral_circularJacobiChartMeasure (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : CayleyUnitaryChart N → ℝ≥0∞) :
    (∫⁻ U,g U ∂circularJacobiChartMeasure s N hs)=
      ∫⁻ H,g (hermitianCayleyChart H) ∂hermitianCauchyMeasure s N hs := by
  rw [←map_hermitianCauchyMeasure_cayleyChart s N hs]
  exact lintegral_map_equiv g (cayleyMeasurableEquiv N)

theorem integral_circularJacobiChartMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (g : CayleyUnitaryChart N → E) :
    (∫ U,g U ∂circularJacobiChartMeasure s N hs)=
      ∫ H,g (hermitianCayleyChart H) ∂hermitianCauchyMeasure s N hs := by
  rw [←map_hermitianCauchyMeasure_cayleyChart s N hs]
  exact integral_map_equiv (cayleyMeasurableEquiv N) g

theorem integrable_circularJacobiChartMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (g : CayleyUnitaryChart N → E) :
    Integrable g (circularJacobiChartMeasure s N hs) ↔
      Integrable (fun H => g (hermitianCayleyChart H)) (hermitianCauchyMeasure s N hs) := by
  rw [←map_hermitianCauchyMeasure_cayleyChart s N hs]
  exact integrable_map_equiv (cayleyMeasurableEquiv N) g

theorem circularJacobiChartMeasure_eq_haar_comap (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    circularJacobiChartMeasure s N hs=
      (ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U))).comap
        (Subtype.val : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ) := by
  rw [circularJacobiChartMeasure,circularJacobiMeasure_eq_withDensity_haar s N hs ν]

theorem measurePreserving_circularJacobiChart_subtype (s : ℝ) (N : ℕ) (hs : 0<s) :
    MeasurePreserving (Subtype.val : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ)
      (circularJacobiChartMeasure s N hs) (circularJacobiMeasure s N hs) :=
  ⟨measurable_subtype_coe,map_circularJacobiChartMeasure_subtype s N hs⟩

end CauchyMoments
end
