module

public import OrbitalBeta.Boundary.PositiveSpikeFamily
public import OrbitalBeta.Boundary.MixtureConstruction

/-! Actual restricted mixtures of the constructed one-positive-spike extremal
family. The prescribed parameter law is recovered by the same O-V boundary
extractor. No surjectivity onto all coherent array laws is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace OrbitalBeta
open Draft Foundations

/-- The actual probability kernel of the constructed positive-spike pure family. -/
def positiveSpikeKernel (t : PositiveTheta) : Kernel (ℝ≥0 × ℝ) Draft.Array where
  toFun p := (positiveSpikePure t p : Measure Draft.Array)
  measurable' := measurable_subtype_coe.comp (measurable_positiveSpikePure t)

instance positiveSpikeKernel_isMarkov (t : PositiveTheta) : IsMarkovKernel (positiveSpikeKernel t) :=
  ⟨fun p => (positiveSpikePure t p).property⟩

/-- The actual probability mixture indexed by a law of spike/background parameters. -/
def positiveSpikeMix (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) : Draft.Law :=
  ⟨positiveSpikeKernel t ∘ₘ (ν : Measure (ℝ≥0 × ℝ)), inferInstance⟩

theorem positiveSpikeMix_formula (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ))
    (E : Set Draft.Array) (hE : MeasurableSet E) :
    (positiveSpikeMix t ν : Measure Draft.Array) E =
      ∫⁻ p, (positiveSpikePure t p : Measure Draft.Array) E ∂(ν : Measure (ℝ≥0 × ℝ)) :=
  Measure.bind_apply hE (Kernel.aemeasurable _)

/-- These restricted mixtures are coherent for the actual finite-theta links. -/
theorem positiveSpikeMix_coherent (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Coherent (dixonAnderson (.finite t)) (positiveSpikeMix t ν) := by
  constructor
  · exact Measure.ae_comp_of_ae_ae measurableSet_isInterlacing
      (ae_of_all _ fun p => (positiveSpikePure_coherent t p).1)
  · intro n E hE B hB
    have hEa : MeasurableSet E := tailSigma_le (n+1) E hE
    have hEB : MeasurableSet (E ∩ {a : Draft.Array | a n ∈ B}) :=
      hEa.inter ((measurable_pi_apply n) hB)
    have hf : Measurable (fun a : Draft.Array => dixonAnderson (.finite t) n (a (n+1)) B) :=
      ((dixonAnderson (.finite t) n).measurable_coe hB).comp (measurable_pi_apply (n+1))
    rw [positiveSpikeMix_formula t ν _ hEB]
    calc
      _ = ∫⁻ p, ∫⁻ a in E, dixonAnderson (.finite t) n (a (n+1)) B
          ∂(positiveSpikePure t p : Measure Draft.Array) ∂(ν : Measure (ℝ≥0 × ℝ)) := by
        apply lintegral_congr
        intro p
        exact (positiveSpikePure_coherent t p).2 n E hE B hB
      _ = _ := by
        rw [← lintegral_indicator hEa]
        change _ = ∫⁻ a, E.indicator (fun a => dixonAnderson (.finite t) n (a (n+1)) B) a
          ∂Measure.bind (ν : Measure (ℝ≥0 × ℝ)) (positiveSpikeKernel t)
        rw [Measure.lintegral_bind (Kernel.aemeasurable _) (hf.indicator hEa).aemeasurable]
        apply lintegral_congr
        intro p
        exact (lintegral_indicator hEa _).symm

/-- The common O-V extractor recovers each pure positive-spike parameter. -/
theorem positiveSpikePure_boundary_pushforward (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Measure.map ovBoundary (positiveSpikePure t p : Measure Draft.Array) =
      Measure.dirac (positiveSpikeParameterOmega p) := by
  have he : ovBoundary =ᵐ[(positiveSpikePure t p : Measure Draft.Array)]
      (fun _ => positiveSpikeParameterOmega p) :=
    (positiveSpikePure_ae_ovLimit t p).mono fun _ h => ovBoundary_eq_of_ovLimit h
  rw [Measure.map_congr he, Measure.map_const]
  simp

/-- Mapping the actual pure kernel through the O-V boundary gives the
measurable deterministic embedding of the parameter plane into Omega. -/
theorem positiveSpikeKernel_map_boundary (t : PositiveTheta) :
    (positiveSpikeKernel t).map ovBoundary =
      Kernel.deterministic positiveSpikeParameterOmega
        measurableEmbedding_positiveSpikeParameterOmega.measurable := by
  apply Kernel.ext
  intro p
  rw [Kernel.map_apply _ measurable_ovBoundary, Kernel.deterministic_apply]
  exact positiveSpikePure_boundary_pushforward t p

/-- The SAME boundary map has exactly the prescribed Omega mixing law. -/
theorem positiveSpikeMix_boundary_pushforward (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Measure.map ovBoundary (positiveSpikeMix t ν : Measure Draft.Array) =
      Measure.map positiveSpikeParameterOmega (ν : Measure (ℝ≥0 × ℝ)) := by
  change Measure.map ovBoundary (positiveSpikeKernel t ∘ₘ (ν : Measure (ℝ≥0 × ℝ))) = _
  rw [Measure.map_comp _ _ measurable_ovBoundary, positiveSpikeKernel_map_boundary,
    Measure.deterministic_comp_eq_map]

/-- The actual prescribed parameter law is recovered from the mixed array. -/
theorem positiveSpikeMix_parameter_pushforward (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Measure.map (positiveSpikeRecover ∘ ovBoundary) (positiveSpikeMix t ν : Measure Draft.Array) =
      (ν : Measure (ℝ≥0 × ℝ)) := by
  rw [← Measure.map_map measurable_positiveSpikeRecover measurable_ovBoundary,
    positiveSpikeMix_boundary_pushforward,
    Measure.map_map measurable_positiveSpikeRecover
      measurableEmbedding_positiveSpikeParameterOmega.measurable]
  have h : positiveSpikeRecover ∘ positiveSpikeParameterOmega = id :=
    funext positiveSpikeRecover_parameter
  rw [h, Measure.map_id]

/-- Recovery proves injectivity after constructing the mixtures and their
prescribed boundary laws; no injectivity premise is used. -/
theorem positiveSpikeMix_injective (t : PositiveTheta) : Function.Injective (positiveSpikeMix t) := by
  intro ν ρ h
  apply ProbabilityMeasure.toMeasure_injective
  rw [← positiveSpikeMix_parameter_pushforward t ν,
    ← positiveSpikeMix_parameter_pushforward t ρ, h]

/-- Every constructed restricted mixture has an actual O-V limit, recovered
by the same measurable boundary extractor. -/
theorem positiveSpikeMix_ae_ovLimit (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    ∀ᵐ a ∂(positiveSpikeMix t ν : Measure Draft.Array), OVLimit a (ovBoundary a) := by
  have hhas : ∀ᵐ a ∂(positiveSpikeMix t ν : Measure Draft.Array), HasOVLimit a :=
    Measure.ae_comp_of_ae_ae measurableSet_hasOVLimit
      (ae_of_all _ fun p => (positiveSpikePure_ae_ovLimit t p).mono
        fun a ha => (⟨positiveSpikeParameterOmega p, ha⟩ : HasOVLimit a))
  exact hhas.mono fun a ha => (hasOVLimit_iff_boundary a).mp ha

/-- The recovered Omega parameter lies in the actual one-spike parameter image. -/
theorem positiveSpikeMix_ae_parameter_image (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    ∀ᵐ a ∂(positiveSpikeMix t ν : Measure Draft.Array),
      positiveSpikeParameterOmega (positiveSpikeRecover (ovBoundary a)) = ovBoundary a := by
  apply Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun
      (measurableEmbedding_positiveSpikeParameterOmega.measurable.comp
        (measurable_positiveSpikeRecover.comp measurable_ovBoundary)) measurable_ovBoundary)
  apply ae_of_all
  intro p
  filter_upwards [positiveSpikePure_ae_ovLimit t p] with a ha
  change positiveSpikeParameterOmega (positiveSpikeRecover (ovBoundary a)) = ovBoundary a
  rw [ovBoundary_eq_of_ovLimit ha, positiveSpikeRecover_parameter]

/-- The prescribed spike/background parameter can be read directly from the
mixed array's boundary, and gives its O-V limit. -/
theorem positiveSpikeMix_ae_recovered_ovLimit (t : PositiveTheta)
    (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    ∀ᵐ a ∂(positiveSpikeMix t ν : Measure Draft.Array),
      OVLimit a (positiveSpikeParameterOmega (positiveSpikeRecover (ovBoundary a))) := by
  filter_upwards [positiveSpikeMix_ae_ovLimit t ν, positiveSpikeMix_ae_parameter_image t ν]
    with a ha hp
  rwa [hp]

end OrbitalBeta
