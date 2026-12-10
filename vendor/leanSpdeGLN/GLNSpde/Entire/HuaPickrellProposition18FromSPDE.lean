import GLNSpde.Entire.HuaPickrellProposition18Reduction

/-! The Proposition 1.8 assembly for a proof of the pre-excess equation
using the particular SPDE martingale supplied by the proposition. -/

noncomputable section
open MeasureTheory

namespace GLNSpde
open Draft

/-- Derive Proposition 1.8 when (70) follows from the supplied entire
SPDE martingale. The same witness gives the first-coefficient identity. -/
theorem proposition18_of_ISDE (s : ℂ) (μ : PathLaw (LP (1 / 2)))
    (hPre : assumption17 μ →
      ∀ M, isSPDEMartingale Subtype.val μ (hpDrift s) 2 M →
        huaPickrellReciprocalPreExcessWeakEquation s μ) :
    proposition18 s (1 / 2) μ := by
  intro hAss M hM
  exact ⟨huaPickrell_gammaEquation_of_isSPDEMartingale s hM,
    μ.map huaPickrellReciprocalGraphPath,
    huaPickrellReciprocalGraphLaw μ hAss,
    huaPickrellReciprocalWeakEquation_of_preExcess s μ hAss (hPre hAss M hM)⟩

theorem proposition18OnCauchyLimit_of_ISDE (s : ℂ)
    (hPre : ∀ μ : PathLaw (LP (1 / 2)), assumption17 μ →
      ∀ M, isSPDEMartingale Subtype.val μ (hpDrift s) 2 M →
        huaPickrellReciprocalPreExcessWeakEquation s μ) :
    proposition18OnCauchyLimit s := by
  intro _ H _ _ f
  exact proposition18_of_ISDE s (H f) (hPre (H f))

end GLNSpde
