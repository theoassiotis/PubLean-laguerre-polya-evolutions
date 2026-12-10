module

public import OrbitalBeta.Boundary.AbstractBoundary
public import OrbitalBeta.Boundary.FiniteMixtureReduction
public import OrbitalBeta.Boundary.OrbitalOVNecessity
public import OrbitalBeta.Foundations.OneRowJackBranching

/-! Exact abstract decomposition and explicit remaining-input consumers. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit
open Draft Foundations

example (θ : Theta) (M : Law) (hM : Coherent (OrbitalBeta.dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Array),
      Extremal (OrbitalBeta.dixonAnderson θ) (OrbitalBeta.tailConditionalArrayLaw M a) :=
  OrbitalBeta.extremal_tailConditionalArrayLaw_ae θ M hM

example (t : PositiveTheta) (pure : Omega → Law) (hm : OrbitalBeta.PureMeasurable pure)
    (hc : Classification (.finite t) (OrbitalBeta.dixonAnderson (.finite t)) pure) :
    BoundaryInterface t := OrbitalBeta.boundaryInterfaceOfClassification t pure hm hc

#print axioms OrbitalBeta.hasOVLimit_of_orbitalPrefixLaw_convergence
#print axioms OrbitalBeta.extremal_iff_orbitalPrefixLaw_ae_tendsto
#print axioms ae_condExpKernel_ae_eq_self
#print axioms ae_condExpKernel_ae_eq_map
#print axioms OrbitalBeta.coherent_tailConditionalArrayLaw_ae
#print axioms OrbitalBeta.extremal_tailConditionalArrayLaw_ae
#print axioms OrbitalBeta.exists_abstractBoundary_representation
#print axioms OrbitalBeta.abstractBoundaryMixture_coherent
#print axioms OrbitalBeta.finite_classification_pure_ae_ovLimit
#print axioms OrbitalBeta.mixtureClassification_of_finite_classification
#print axioms OrbitalBeta.boundaryRecovery_of_finite_classification
#print axioms OrbitalBeta.boundaryInterfaceOfClassification
#print axioms integral_oneRowJack_dixonAnderson
#print axioms integral_oneRowJack_dixonAnderson_pochhammer

end OrbitalBeta.Audit
