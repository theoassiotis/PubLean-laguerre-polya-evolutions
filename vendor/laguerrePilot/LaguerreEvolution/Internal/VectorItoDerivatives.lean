module

public import LaguerreEvolution.Internal.FiniteVectorTaylor
import Mathlib.Tactic

/-! Literal coordinate first and second Fréchet derivatives. -/

@[expose] public section

namespace LaguerreGeneral.Internal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def vectorPartial (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def vectorSecondPartial (f : (ι → ℝ) → ℝ) (i j : ι) (x : ι → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)

lemma vectorPartial_continuous (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : ι) :
    Continuous (vectorPartial f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma vectorSecondPartial_continuous (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : ι) :
    Continuous (vectorSecondPartial f i j) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((hd.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const

end LaguerreGeneral.Internal
