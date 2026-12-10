module

public import OrbitalBeta.Foundations.WeightedTraceNecessity
public import OrbitalBeta.Boundary.FiniteOVReduction
public import OrbitalBeta.Foundations.NormalizedPolynomialLimit

/-! Scalar necessity and the exact remaining bottom-law obligation.
BottomDirichletLaw is an explicit unproved input to the conditional results. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) (a : Draft.Array) (ω : Omega) :
    OVLimit a ω ↔ Tendsto
      (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) :=
  ovLimit_iff_tendsto_weightedTraceLaw t a ω

example (t : PositiveTheta) (hbottom : OrbitalBeta.BottomDirichletLaw t) (M : Law)
    (hM : Extremal (OrbitalBeta.dixonAnderson (.finite t)) M) :
    ∃! ω : Omega, ∀ᵐ a ∂(M : Measure Array), OVLimit a ω :=
  OrbitalBeta.extremal_finite_unique_ov_parameter_of_bottomDirichletLaw t hbottom M hM

#print axioms uniform_rowStatistics_bound_of_weightedTrace_tight
#print axioms exists_ovLimit_of_weightedTraceLaw_convergence
#print axioms ovLimit_iff_tendsto_weightedTraceLaw
#print axioms OrbitalBeta.extremal_bottomLaw_ae_tendsto
#print axioms OrbitalBeta.extremal_finite_ae_hasOVLimit_of_bottomDirichletLaw
#print axioms OrbitalBeta.extremal_finite_unique_ov_parameter_of_bottomDirichletLaw
#print axioms tendsto_normalizedRootPolynomial_coeff
#print axioms tendsto_finiteGeneratingCoefficient_canonicalCoefficient

end OrbitalBeta.Audit
