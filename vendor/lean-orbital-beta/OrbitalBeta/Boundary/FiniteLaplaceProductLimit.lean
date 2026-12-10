module

public import OrbitalBeta.Boundary.FiniteLaplaceLimit
public import OrbitalBeta.Foundations.DiagonalLaplace



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

theorem finiteDiagonalLaplace_eq_product (t : PositiveTheta) (ω : Omega) {z : ℂ}
    (hz : z ∈ finiteLaplaceStrip t ω) :
    finiteDiagonalLaplace t ω z = diagonalLaplaceProduct t ω z :=
  complexLaplace_finiteDiagonalLaw t ω z hz

/-- The actual orbital bottom transforms converge locally uniformly to the
explicit convergent product on exactly the paper's symmetric open strip. -/
theorem tendstoLocallyUniformlyOn_finiteBottomLaplace_product
    (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    TendstoLocallyUniformlyOn (fun n z => finiteBottomLaplace t n (a n) z)
      (diagonalLaplaceProduct t ω) atTop (finiteLaplaceStrip t ω) := by
  have h := tendstoLocallyUniformlyOn_finiteBottomLaplace_of_ovLimit t hω
  exact h.congr_right (fun z hz => finiteDiagonalLaplace_eq_product t ω hz)

theorem tendstoLocallyUniformly_finiteBottomLaplace_product_of_maxAlpha_zero
    (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (hm : max (ω.alphaPlus 0) (ω.alphaMinus 0) = 0) :
    TendstoLocallyUniformly (fun n z => finiteBottomLaplace t n (a n) z)
      (diagonalLaplaceProduct t ω) atTop := by
  have hstrip : finiteLaplaceStrip t ω = Set.univ := by
    ext z
    simp only [finiteLaplaceStrip, hm, mul_zero, t.property, Set.ofPred_true]
  have h := tendstoLocallyUniformlyOn_finiteBottomLaplace_product t hω
  rwa [hstrip, tendstoLocallyUniformlyOn_univ] at h

end OrbitalBeta
