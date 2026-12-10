module

public import OrbitalBeta.Boundary.PositiveSpikeMixtures
public import OrbitalBeta.Boundary.PositiveSpikeGammaLaw

/-! Exact consumers for the constructed positive-spike family and its
restricted mixtures. These are not a classification of all Omega. -/
@[expose] public section
open MeasureTheory
open scoped NNReal
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Extremal (OrbitalBeta.dixonAnderson (.finite t)) (OrbitalBeta.positiveSpikePure t p) ∧
      IIDDiagonal (.finite t) (positiveSpikeParameterOmega p) (OrbitalBeta.positiveSpikePure t p) ∧
      ∀ᵐ a ∂(OrbitalBeta.positiveSpikePure t p : Measure Draft.Array),
        OVLimit a (positiveSpikeParameterOmega p) :=
  ⟨OrbitalBeta.positiveSpikePure_extremal t p,
    OrbitalBeta.positiveSpikePure_iidDiagonal t p,
    OrbitalBeta.positiveSpikePure_ae_ovLimit t p⟩

example (t : PositiveTheta) (ν : ProbabilityMeasure (ℝ≥0 × ℝ)) :
    Coherent (OrbitalBeta.dixonAnderson (.finite t)) (OrbitalBeta.positiveSpikeMix t ν) ∧
      Measure.map (positiveSpikeRecover ∘ ovBoundary)
        (OrbitalBeta.positiveSpikeMix t ν : Measure Draft.Array) = (ν : Measure (ℝ≥0 × ℝ)) :=
  ⟨OrbitalBeta.positiveSpikeMix_coherent t ν,
    OrbitalBeta.positiveSpikeMix_parameter_pushforward t ν⟩

#print axioms OrbitalBeta.positiveSpikePure_extremal
#print axioms OrbitalBeta.positiveSpikePure_iidDiagonal
#print axioms OrbitalBeta.positiveSpikePure_ae_ovLimit
#print axioms OrbitalBeta.measurable_positiveSpikePure
#print axioms OrbitalBeta.positiveSpikePure_injective
#print axioms OrbitalBeta.positiveSpikeMix_formula
#print axioms OrbitalBeta.positiveSpikeMix_coherent
#print axioms OrbitalBeta.positiveSpikeMix_boundary_pushforward
#print axioms OrbitalBeta.positiveSpikeMix_parameter_pushforward
#print axioms OrbitalBeta.positiveSpikeMix_injective
#print axioms OrbitalBeta.positiveSpikeGammaLaw_coherent
#print axioms OrbitalBeta.positiveSpikeGammaLaw_row
#print axioms OrbitalBeta.positiveSpikeGammaLaw_unique

end OrbitalBeta.Audit
