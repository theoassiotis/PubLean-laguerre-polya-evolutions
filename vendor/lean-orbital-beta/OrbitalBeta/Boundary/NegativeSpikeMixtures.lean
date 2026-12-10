module

public import OrbitalBeta.Boundary.NegativeSpikeFamily
public import OrbitalBeta.Boundary.PositiveSpikeMixtures
public import OrbitalBeta.Boundary.MixtureConstruction

/-! Actual restricted mixtures of the constructed one-negative-spike extremal
family. The prescribed parameter law is recovered by the same O-V boundary
extractor. No surjectivity onto all coherent array laws is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace OrbitalBeta
open Draft Foundations

/-- Recover the spike size and signed flat background from a negative-spike
Omega parameter. This is defined measurably on all Omega. -/
def negativeSpikeRecover (ω : Omega) : ℝ≥0 × ℝ :=
  (⟨ω.alphaMinus 0, ω.minus_nonneg 0⟩, ω.gamma1 + ω.alphaMinus 0)

theorem measurable_negativeSpikeRecover : Measurable negativeSpikeRecover :=
  ((measurable_alphaMinus_eval 0).subtype_mk).prodMk
    (measurable_gamma1.add (measurable_alphaMinus_eval 0))

theorem negativeSpikeRecover_parameter (p : ℝ≥0 × ℝ) :
    negativeSpikeRecover (negativeSpikeParameterOmega p) = p := by
  apply Prod.ext
  · apply NNReal.coe_injective
    simp only [negativeSpikeRecover, negativeSpikeParameterOmega_alphaMinus, ite_true]
    rfl
  · change (negativeSpikeParameterOmega p).gamma1 +
      (negativeSpikeParameterOmega p).alphaMinus 0 = p.2
    rw [negativeSpikeParameterOmega_gamma1, negativeSpikeParameterOmega_alphaMinus]
    simp

/-- The actual probability kernel of the constructed negative-spike pure family. -/
def negativeSpikeKernel (t : PositiveTheta) : Kernel (ℝ≥0 × ℝ) Draft.Array where
  toFun p := (negativeSpikePure t p : Measure Draft.Array)
  measurable' := measurable_subtype_coe.comp (measurable_negativeSpikePure t)

instance negativeSpikeKernel_isMarkov (t : PositiveTheta) : IsMarkovKernel (negativeSpikeKernel t) :=
  ⟨fun p => (negativeSpikePure t p).property⟩

/-- The actual probability mixture indexed by a law of spike/background parameters. -/
def negativeSpikeMix (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) : Draft.Law :=
  ⟨negativeSpikeKernel t ∘ₘ (ν : Measure (ℝ≥0 × ℝ)), inferInstance⟩

theorem negativeSpikeMix_formula (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ))
    (E : Set Draft.Array) (hE : MeasurableSet E) :
    (negativeSpikeMix t ν : Measure Draft.Array) E =
      ∫⁻ p, (negativeSpikePure t p : Measure Draft.Array) E ∂(ν : Measure (ℝ≥0 × ℝ)) :=
  Measure.bind_apply hE (Kernel.aemeasurable _)

/-- The negative mixture is exactly the reflection of the corresponding
positive mixture with the background parameter negated. -/
theorem negativeSpikeMix_eq_reflect_positive (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    negativeSpikeMix t ν = reflectLaw (positiveSpikeMix t
      ((Measure.map spikeParameterNegBackground (ν : Measure (ℝ≥0 × ℝ))).toProbabilityMeasure)) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro E hE
  rw [negativeSpikeMix_formula t ν E hE, reflectLaw_coe,
    Measure.map_apply measurable_reflectArray hE,
    positiveSpikeMix_formula _ _ _ (measurable_reflectArray hE)]
  change _ = ∫⁻ p, (positiveSpikePure t p : Measure Draft.Array) (reflectArray ⁻¹' E)
    ∂Measure.map spikeParameterNegBackground (ν : Measure (ℝ≥0 × ℝ))
  have hm : Measurable (fun p : ℝ≥0 × ℝ =>
      (positiveSpikePure t p : Measure Draft.Array) (reflectArray ⁻¹' E)) :=
    (Measure.measurable_coe (measurable_reflectArray hE)).comp
      (measurable_subtype_coe.comp (measurable_positiveSpikePure t))
  rw [lintegral_map hm
    continuous_spikeParameterNegBackground.measurable]
  apply lintegral_congr
  intro p
  change (reflectLaw (positiveSpikePure t (spikeParameterNegBackground p)) :
      Measure Draft.Array) E = _
  rw [reflectLaw_coe, Measure.map_apply measurable_reflectArray hE]

/-- These restricted negative mixtures are coherent by the checked reflection
of actual positive mixtures. -/
theorem negativeSpikeMix_coherent (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Coherent (dixonAnderson (.finite t)) (negativeSpikeMix t ν) := by
  rw [negativeSpikeMix_eq_reflect_positive]
  exact coherent_reflectLaw (.finite t) _ (positiveSpikeMix_coherent t _)

/-- The common O-V extractor recovers each pure negative-spike parameter. -/
theorem negativeSpikePure_boundary_pushforward (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Measure.map ovBoundary (negativeSpikePure t p : Measure Draft.Array) =
      Measure.dirac (negativeSpikeParameterOmega p) := by
  have he : ovBoundary =ᵐ[(negativeSpikePure t p : Measure Draft.Array)]
      (fun _ => negativeSpikeParameterOmega p) :=
    (negativeSpikePure_ae_ovLimit t p).mono fun _ h => ovBoundary_eq_of_ovLimit h
  rw [Measure.map_congr he, Measure.map_const]
  simp

/-- Mapping the actual pure kernel through the O-V boundary gives the
measurable deterministic embedding of the parameter plane into Omega. -/
theorem negativeSpikeKernel_map_boundary (t : PositiveTheta) :
    (negativeSpikeKernel t).map ovBoundary =
      Kernel.deterministic negativeSpikeParameterOmega
        measurableEmbedding_negativeSpikeParameterOmega.measurable := by
  apply Kernel.ext
  intro p
  rw [Kernel.map_apply _ measurable_ovBoundary, Kernel.deterministic_apply]
  exact negativeSpikePure_boundary_pushforward t p

/-- The SAME boundary map has exactly the prescribed Omega mixing law. -/
theorem negativeSpikeMix_boundary_pushforward (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Measure.map ovBoundary (negativeSpikeMix t ν : Measure Draft.Array) =
      Measure.map negativeSpikeParameterOmega (ν : Measure (ℝ≥0 × ℝ)) := by
  change Measure.map ovBoundary (negativeSpikeKernel t ∘ₘ (ν : Measure (ℝ≥0 × ℝ))) = _
  rw [Measure.map_comp _ _ measurable_ovBoundary, negativeSpikeKernel_map_boundary,
    Measure.deterministic_comp_eq_map]

/-- The actual prescribed parameter law is recovered from the mixed array. -/
theorem negativeSpikeMix_parameter_pushforward (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Measure.map (negativeSpikeRecover ∘ ovBoundary) (negativeSpikeMix t ν : Measure Draft.Array) =
      (ν : Measure (ℝ≥0 × ℝ)) := by
  rw [← Measure.map_map measurable_negativeSpikeRecover measurable_ovBoundary,
    negativeSpikeMix_boundary_pushforward,
    Measure.map_map measurable_negativeSpikeRecover
      measurableEmbedding_negativeSpikeParameterOmega.measurable]
  have h : negativeSpikeRecover ∘ negativeSpikeParameterOmega = id :=
    funext negativeSpikeRecover_parameter
  rw [h, Measure.map_id]

/-- Recovery proves injectivity after constructing the mixtures and their
prescribed boundary laws; no injectivity premise is used. -/
theorem negativeSpikeMix_injective (t : PositiveTheta) : Function.Injective (negativeSpikeMix t) := by
  intro ν ρ h
  apply ProbabilityMeasure.toMeasure_injective
  rw [← negativeSpikeMix_parameter_pushforward t ν,
    ← negativeSpikeMix_parameter_pushforward t ρ, h]

/-- Every constructed restricted mixture has an actual O-V limit, recovered
by the same measurable boundary extractor. -/
theorem negativeSpikeMix_ae_ovLimit (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    ∀ᵐ a ∂(negativeSpikeMix t ν : Measure Draft.Array), OVLimit a (ovBoundary a) := by
  have hhas : ∀ᵐ a ∂(negativeSpikeMix t ν : Measure Draft.Array), HasOVLimit a :=
    Measure.ae_comp_of_ae_ae measurableSet_hasOVLimit
      (ae_of_all _ fun p => (negativeSpikePure_ae_ovLimit t p).mono
        fun a ha => (⟨negativeSpikeParameterOmega p, ha⟩ : HasOVLimit a))
  exact hhas.mono fun a ha => (hasOVLimit_iff_boundary a).mp ha

/-- The recovered Omega parameter lies in the actual one-spike parameter image. -/
theorem negativeSpikeMix_ae_parameter_image (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    ∀ᵐ a ∂(negativeSpikeMix t ν : Measure Draft.Array),
      negativeSpikeParameterOmega (negativeSpikeRecover (ovBoundary a)) = ovBoundary a := by
  apply Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun
      (measurableEmbedding_negativeSpikeParameterOmega.measurable.comp
        (measurable_negativeSpikeRecover.comp measurable_ovBoundary)) measurable_ovBoundary)
  apply ae_of_all
  intro p
  filter_upwards [negativeSpikePure_ae_ovLimit t p] with a ha
  change negativeSpikeParameterOmega (negativeSpikeRecover (ovBoundary a)) = ovBoundary a
  rw [ovBoundary_eq_of_ovLimit ha, negativeSpikeRecover_parameter]

/-- The prescribed spike/background parameter can be read directly from the
mixed array's boundary, and gives its O-V limit. -/
theorem negativeSpikeMix_ae_recovered_ovLimit (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    ∀ᵐ a ∂(negativeSpikeMix t ν : Measure Draft.Array),
      OVLimit a (negativeSpikeParameterOmega (negativeSpikeRecover (ovBoundary a))) := by
  filter_upwards [negativeSpikeMix_ae_ovLimit t ν, negativeSpikeMix_ae_parameter_image t ν]
    with a ha hp
  rwa [hp]

end OrbitalBeta
