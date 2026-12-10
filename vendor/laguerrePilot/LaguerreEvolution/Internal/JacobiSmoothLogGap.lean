module

public import LaguerreEvolution.Internal.JacobiLogGapSquare
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

/-! Literal global C² even pair-log cutoffs with ACTUAL logarithmic jets,
including threshold contact, and the bounds needed for stopped barriers. -/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiSmoothLogGap (δ x : ℝ) : ℝ :=
  (1/2)*Real.log (jacobiLogGapSquare δ x)
lemma jacobiSmoothLogGap_contDiff (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ 2 (jacobiSmoothLogGap δ) := by
  exact contDiff_const.mul ((jacobiLogGapSquare_contDiff δ).log
    (fun x => (jacobiLogGapSquare_pos δ hδ x).ne'))
lemma jacobiSmoothLogGap_even (δ x : ℝ) : jacobiSmoothLogGap δ (-x)=jacobiSmoothLogGap δ x := by
  rw [jacobiSmoothLogGap,jacobiSmoothLogGap,jacobiLogGapSquare_even]
lemma jacobiSmoothLogGap_eq_log_of_large (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : δ^2/2 ≤ x^2) :
    jacobiSmoothLogGap δ x=Real.log |x| := by
  rw [jacobiSmoothLogGap,jacobiLogGapSquare_eq_square δ hδ x hx,Real.log_pow,Real.log_abs]
  ring
lemma jacobiSmoothLogGap_log_jets (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : δ ≤ |x|) :
    jacobiSmoothLogGap δ x=Real.log |x| ∧
      deriv (jacobiSmoothLogGap δ) x=1/x ∧ iteratedDeriv 2 (jacobiSmoothLogGap δ) x= -(1/x^2) := by
  have hx2 : δ^2 ≤ x^2 := by
    have hh := (sq_le_sq₀ hδ.le (abs_nonneg x)).mpr hx
    simpa only [sq_abs] using hh
  have hxstrict : δ^2/2 < x^2 := by nlinarith only [hx2,sq_pos_of_pos hδ]
  have he : jacobiSmoothLogGap δ =ᶠ[𝓝 x] Real.log := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds hxstrict] with y hy
    rw [jacobiSmoothLogGap_eq_log_of_large δ hδ y hy.le,Real.log_abs]
  refine ⟨jacobiSmoothLogGap_eq_log_of_large δ hδ x hxstrict.le,?_,?_⟩
  · simpa only [Real.deriv_log,one_div] using he.deriv_eq
  · have ht (g : ℝ → ℝ) : iteratedDeriv 2 g=deriv (deriv g) := by
      rw [show (2 : ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [ht]
    have h := he.deriv.deriv_eq
    rw [Real.deriv_log',deriv_inv] at h
    simpa only [one_div] using h
lemma jacobiSmoothLogGap_nonpos (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) (hx : |x| ≤ 1) :
    jacobiSmoothLogGap δ x ≤ 0 := by
  have h := Real.log_nonpos (jacobiLogGapSquare_pos δ hδ x).le (jacobiLogGapSquare_le_one δ hδ hδ1 x hx)
  dsimp only [jacobiSmoothLogGap]
  linarith only [h]
lemma jacobiSmoothLogGap_lower_bound (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    Real.log (δ/2) ≤ jacobiSmoothLogGap δ x := by
  have hh : (δ/2)^2 ≤ jacobiLogGapSquare δ x := by
    convert jacobiLogGapSquare_lower_bound δ hδ x using 1; ring
  have h := Real.log_le_log (sq_pos_of_pos (half_pos hδ)) hh
  rw [Real.log_pow] at h
  dsimp only [jacobiSmoothLogGap]
  norm_num at h
  linarith only [h]

end LaguerreGeneral.Internal
