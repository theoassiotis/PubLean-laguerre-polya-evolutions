module

public import OrbitalBeta.Boundary.FiniteLaplaceProductLimit

/-! Full-strip Laplace convergence with the actual explicit product limit. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    TendstoLocallyUniformlyOn (fun n z => OrbitalBeta.finiteBottomLaplace t n (a n) z)
      (OrbitalBeta.finiteDiagonalLaplace t ω) atTop (OrbitalBeta.finiteLaplaceStrip t ω) :=
  OrbitalBeta.tendstoLocallyUniformlyOn_finiteBottomLaplace_of_ovLimit t hω

#print axioms uniform_exp_abs_weightedTraceLaw_of_ovLimit
#print axioms tendstoLocallyUniformlyOn_complexLaplace_of_lintegral_bound
#print axioms OrbitalBeta.integrable_finiteBottomLaplace
#print axioms OrbitalBeta.integrable_finiteDiagonalLaplace
#print axioms OrbitalBeta.tendstoLocallyUniformlyOn_finiteBottomLaplace_of_ovLimit
#print axioms OrbitalBeta.finiteDiagonalLaplace_imaginary
#print axioms complexLaplace_finiteDiagonalLaw_explicit
#print axioms analyticOnNhd_diagonalLaplaceProduct
#print axioms OrbitalBeta.tendstoLocallyUniformlyOn_finiteBottomLaplace_product

end OrbitalBeta.Audit
