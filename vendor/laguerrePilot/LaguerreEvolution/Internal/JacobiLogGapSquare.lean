module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! Literal even positive smoothing of the square, agreeing with x² outside
a fixed small region. No derivative bound uniform in the cutoff is claimed. -/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiLogGapSquare (δ x : ℝ) : ℝ :=
  let w := Real.smoothTransition (4*x^2/δ^2-1)
  w*x^2+(1-w)*(δ^2/4)
lemma jacobiLogGapSquare_contDiff (δ : ℝ) : ContDiff ℝ 2 (jacobiLogGapSquare δ) := by
  unfold jacobiLogGapSquare
  fun_prop
lemma jacobiLogGapSquare_even (δ x : ℝ) : jacobiLogGapSquare δ (-x)=jacobiLogGapSquare δ x := by
  simp only [jacobiLogGapSquare,neg_sq]
lemma jacobiLogGapSquare_lower_bound (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    δ^2/4 ≤ jacobiLogGapSquare δ x := by
  have hδ2 : 0 < δ^2 := sq_pos_of_pos hδ
  by_cases hx : x^2 ≤ δ^2/4
  · have hf : 4*x^2/δ^2 ≤ 1 := (div_le_iff₀ hδ2).mpr (by nlinarith only [hx])
    have hw := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hf)
    simpa only [jacobiLogGapSquare,hw,zero_mul,sub_zero,one_mul,zero_add] using (le_rfl : δ^2/4 ≤ δ^2/4)
  · have hh := mul_nonneg (Real.smoothTransition.nonneg (4*x^2/δ^2-1))
      (sub_nonneg.mpr (le_of_not_ge hx))
    dsimp only [jacobiLogGapSquare]
    nlinarith only [hh]
lemma jacobiLogGapSquare_pos (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 < jacobiLogGapSquare δ x :=
  lt_of_lt_of_le (by positivity) (jacobiLogGapSquare_lower_bound δ hδ x)
lemma jacobiLogGapSquare_eq_square (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : δ^2/2 ≤ x^2) :
    jacobiLogGapSquare δ x=x^2 := by
  have hδ2 : 0 < δ^2 := sq_pos_of_pos hδ
  have hf : (2 : ℝ) ≤ 4*x^2/δ^2 := (le_div_iff₀ hδ2).mpr (by nlinarith only [hx])
  have hw := Real.smoothTransition.one_of_one_le (show 1 ≤ 4*x^2/δ^2-1 by linarith only [hf])
  simp only [jacobiLogGapSquare,hw,one_mul,sub_self,zero_mul,add_zero]
lemma jacobiLogGapSquare_le_one (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) (hx : |x| ≤ 1) :
    jacobiLogGapSquare δ x ≤ 1 := by
  have hx2 : x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx
  have hbase : δ^2/4 ≤ 1 := by nlinarith only [hδ,hδ1]
  have hw0 := Real.smoothTransition.nonneg (4*x^2/δ^2-1)
  have hw1 := Real.smoothTransition.le_one (4*x^2/δ^2-1)
  have hp := mul_nonneg hw0 (sub_nonneg.mpr hx2)
  have hq := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hbase)
  dsimp only [jacobiLogGapSquare]
  nlinarith only [hp,hq]

end LaguerreGeneral.Internal
