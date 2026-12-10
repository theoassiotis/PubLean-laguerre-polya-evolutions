import GLNSpde.Entire.GLContourParticleReceiver
import GLNSpde.Entire.GLPositiveContourParticleLocalTests
import GLNSpde.Entire.GLPositiveJointContourGluing

/-! The stochastic moving-contour proof of Proposition 2.20 in
arXiv:2605.06429v1, on the canonical law of Proposition 2.18. -/

noncomputable section

open MeasureTheory

namespace GLNSpde
open Draft

/-- Invert the zero martingales obtained from the contours, reconstruct
the Brownian family, and remove the enhanced trace surplus in time. -/
theorem proposition220_proved_contours (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) :
    solvesSDE (glBoundaryPathFamily θ v) (fun u => u.val.1) (fun u => u.val.1)
      (glParticleDrift θ) := by
  let μ := positiveCanonicalPathLaw (glBoundaryPathFamily θ v)
  obtain ⟨J, A, hLocal, hComp, hVersion⟩ := exists_glPositiveZeroLocalTests_of_contours θ v hv
  obtain ⟨Y, B, hYa, hBa, hExact, hYLocal, hYComp⟩ :=
    exists_glEnhancedParticleLocalTests_of_zeroLocalTests θ μ
      (ae_glPositiveCanonicalPath_strict θ v hv) J A hVersion hLocal hComp
  exact glParticleISDE_of_entireLocalResiduals θ v hv Y B hYa hBa
    (hExact.mono fun _ hp i t => (hp t).1 i)
    (hExact.mono fun _ hp i j t => (hp t).2 i j) hYLocal hYComp

end GLNSpde
