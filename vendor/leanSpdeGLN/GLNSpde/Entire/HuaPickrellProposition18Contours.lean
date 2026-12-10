import GLNSpde.Entire.HuaPickrellJointContourGluing
import GLNSpde.Entire.HuaPickrellContourReciprocalTests
import GLNSpde.Entire.HuaPickrellProposition18FromSPDE

/-! The direct stochastic moving-contour derivation in §3.3 of
arXiv:2605.06429v1. -/

noncomputable section

namespace GLNSpde
open Draft

/-- The signed pre-excess equation (70) follows from the supplied SPDE
martingale and Assumption 1.7 by the selected contour tests. -/
theorem huaPickrellReciprocalPreExcessWeakEquation_of_SPDE_contours
    (s : ℂ) (μ : PathLaw (LP (1 / 2))) (hAss : assumption17 μ)
    (M : HPJetPath → Path Entire)
    (hM : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) :
    huaPickrellReciprocalPreExcessWeakEquation s μ := by
  obtain ⟨J, A, hLocal, hComp, hVersion⟩ := exists_huaPickrellZeroLocalTests_of_SPDE hM hAss
  exact huaPickrellReciprocalPreExcessWeakEquation_of_zeroLocalTests s μ hAss
    J A hVersion hLocal hComp

/-- Proposition 1.8 from the exact scale-two Cauchy SPDE, retaining its
explicit signed simple-zero hypothesis. The same entire martingale
supplies the first-coefficient equation (71). -/
theorem proposition18_proved_contours (s : ℂ) (μ : PathLaw (LP (1 / 2))) :
    proposition18 s (1 / 2) μ :=
  proposition18_of_ISDE s μ (huaPickrellReciprocalPreExcessWeakEquation_of_SPDE_contours s μ)

end GLNSpde
