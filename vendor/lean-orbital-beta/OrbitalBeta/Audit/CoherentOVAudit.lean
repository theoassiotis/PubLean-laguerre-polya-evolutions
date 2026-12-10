module

public import OrbitalBeta.Boundary.FiniteCoherentOV



@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Audit
open Draft

example : AlmostSureOVExport := OrbitalBeta.almostSureOV

example (t : PositiveTheta) (M : Law)
    (hM : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Array), OVLimit a (Foundations.ovBoundary a) :=
  OrbitalBeta.coherent_finite_ae_ovBoundary t M hM

#print axioms Foundations.ae_tendsto_condExp_iInf
#print axioms Foundations.ae_tendsto_probabilityMeasure_random_of_forall_integral_separable
#print axioms OrbitalBeta.coherent_bottomLaw_ae_tendsto_conditional
#print axioms OrbitalBeta.coherent_finite_ae_hasOVLimit
#print axioms OrbitalBeta.coherent_finite_ae_ovBoundary
#print axioms OrbitalBeta.almostSureOV

end OrbitalBeta.Audit
