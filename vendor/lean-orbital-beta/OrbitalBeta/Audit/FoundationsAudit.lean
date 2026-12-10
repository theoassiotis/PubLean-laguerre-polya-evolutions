module

public import OrbitalBeta.Boundary.MixtureConstruction
public import OrbitalBeta.Foundations.NaturalSeries
public import OrbitalBeta.Foundations.CharacteristicProducts
public import OrbitalBeta.Foundations.GammaMoments
public import OrbitalBeta.Foundations.RowPolynomial

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example : Draft.MeasurableOVExtractor := OrbitalBeta.measurableOVExtractor
example : Draft.OmegaBorelCompatibility := OrbitalBeta.omegaBorelCompatibility
example (t : PositiveTheta) (ω : Omega) : CharacteristicProductsConverge t ω :=
  characteristicProductsConverge t ω
example {θ : Theta} {K L : Links} (hK : IsDixonAnderson θ K) (hL : IsDixonAnderson θ L) :
    K = L := isDixonAnderson_unique hK hL

#print axioms OrbitalBeta.measurableOVExtractor
#print axioms OrbitalBeta.omegaBorelCompatibility
#print axioms omegaDeltaHomeomorph
#print axioms measurableSet_hasOVLimit
#print axioms hasOVLimit_iff_scalarLimits
#print axioms characteristicProductsConverge
#print axioms measurable_seriesValue
#print axioms isDixonAnderson_unique
#print axioms OrbitalBeta.pure_boundary_pushforward
#print axioms OrbitalBeta.mixture_boundary_pushforward
#print axioms OrbitalBeta.mixture_ae_ovLimit
#print axioms OrbitalBeta.boundaryRecovery_of_pure
#print axioms OrbitalBeta.mixture_injective_of_pure
#print axioms OrbitalBeta.mixtureLaw_coherent
#print axioms OrbitalBeta.mixtureLaw_unique
#print axioms OrbitalBeta.mixtureLaw_recovery

end OrbitalBeta.Audit
