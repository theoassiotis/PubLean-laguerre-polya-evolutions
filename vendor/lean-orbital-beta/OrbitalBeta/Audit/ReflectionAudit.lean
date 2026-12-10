module

public import OrbitalBeta.Boundary.NegativeSpikeMixtures

/-! Actual reflection at both theta regimes and the constructed
negative-spike family. Global finite classification remains open. -/
@[expose] public section
open MeasureTheory
open scoped NNReal
namespace OrbitalBeta.Audit
open Draft Foundations

example (θ : Theta) (M : Law) :
    Coherent (OrbitalBeta.dixonAnderson θ) (OrbitalBeta.reflectLaw M) ↔
      Coherent (OrbitalBeta.dixonAnderson θ) M :=
  OrbitalBeta.coherent_reflectLaw_iff θ M

example (θ : Theta) (M : Law) :
    Extremal (OrbitalBeta.dixonAnderson θ) (OrbitalBeta.reflectLaw M) ↔
      Extremal (OrbitalBeta.dixonAnderson θ) M :=
  OrbitalBeta.extremal_reflectLaw_iff θ M

example (t : PositiveTheta) (p : ℝ≥0 × ℝ) :
    Extremal (OrbitalBeta.dixonAnderson (.finite t)) (OrbitalBeta.negativeSpikePure t p) ∧
      IIDDiagonal (.finite t) (OrbitalBeta.negativeSpikeParameterOmega p)
        (OrbitalBeta.negativeSpikePure t p) ∧
      ∀ᵐ a ∂(OrbitalBeta.negativeSpikePure t p : Measure Draft.Array),
        OVLimit a (OrbitalBeta.negativeSpikeParameterOmega p) :=
  ⟨OrbitalBeta.negativeSpikePure_extremal t p,
    OrbitalBeta.negativeSpikePure_iidDiagonal t p,
    OrbitalBeta.negativeSpikePure_ae_ovLimit t p⟩

#print axioms dixonAnderson_map_reflectRow
#print axioms OrbitalBeta.coherent_reflectLaw_iff
#print axioms OrbitalBeta.extremal_reflectLaw_iff
#print axioms OrbitalBeta.iidDiagonal_reflectLaw
#print axioms OrbitalBeta.negativeSpikePure_extremal
#print axioms OrbitalBeta.negativeSpikePure_iidDiagonal
#print axioms OrbitalBeta.negativeSpikePure_ae_ovLimit
#print axioms OrbitalBeta.negativeSpikePure_injective
#print axioms OrbitalBeta.negativeSpikeMix_coherent
#print axioms OrbitalBeta.negativeSpikeMix_parameter_pushforward
#print axioms OrbitalBeta.negativeSpikeMix_injective

end OrbitalBeta.Audit
