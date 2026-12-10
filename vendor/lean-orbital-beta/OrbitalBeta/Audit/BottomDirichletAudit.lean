module

public import OrbitalBeta.Boundary.FiniteBottomDirichlet
public import OrbitalBeta.Foundations.DirichletBranchingPolynomials

/-! Exact all-rank bottom-law and unconditional extremal recovery consumers. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) :
    finiteBottomKernel (.finite t) n b =
      Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t) :=
  finiteBottomKernel_dirichlet t n b

example (t : PositiveTheta) : OrbitalBeta.BottomDirichletLaw t :=
  OrbitalBeta.bottomDirichletLaw t

example (t : PositiveTheta) (M : Law)
    (hM : Extremal (OrbitalBeta.dixonAnderson (.finite t)) M) :
    ∃! ω : Omega, ∀ᵐ a ∂(M : Measure Array), OVLimit a ω :=
  OrbitalBeta.extremal_finite_unique_ov_parameter t M hM

#print axioms measure_eq_of_compact_monomial_integrals_finite
#print axioms gammaPi_map_normalizedWeights_sum
#print axioms dirichletWeights_projective_transport
#print axioms integral_dirichletWeights_rpow_weighted_sum
#print axioms integral_sub_weightedTrace_rpow_total
#print axioms probabilityMeasure_eq_of_Icc_generalizedStieltjes
#print axioms dixonAnderson_map_rowPolynomial_eval
#print axioms dirichletTraceKernel_comp_dixonAnderson
#print axioms finiteBottomKernel_dirichlet
#print axioms OrbitalBeta.bottomDirichletLaw
#print axioms OrbitalBeta.extremal_finite_ae_hasOVLimit
#print axioms OrbitalBeta.extremal_finite_unique_ov_parameter
#print axioms OrbitalBeta.extremal_finite_bottomLaw_eq_diagonalLaw

end OrbitalBeta.Audit
