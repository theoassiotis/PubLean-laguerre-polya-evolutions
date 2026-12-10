module

public import LaguerreEvolution.Internal.JacobiClippedVariance
import Mathlib.Tactic

/-! Literal reciprocal-gap cutoff. The unit-interval bounds suffice for
globally clipped vector coefficients; no uniform-in-cutoff bound is asserted. -/

@[expose] public section

open Set

namespace LaguerreGeneral.Internal

noncomputable def jacobiGapRegularization (δ u : ℝ) : ℝ := u / max (δ ^ 2) (u ^ 2)

lemma jacobiGapRegularization_zero (δ : ℝ) : jacobiGapRegularization δ 0 = 0 := by
  simp only [jacobiGapRegularization, zero_div]

lemma jacobiGapRegularization_neg (δ u : ℝ) :
    jacobiGapRegularization δ (-u) = -jacobiGapRegularization δ u := by
  simp only [jacobiGapRegularization, neg_sq, neg_div]

lemma jacobiGapRegularization_continuous (δ : ℝ) (hδ : 0 < δ) :
    Continuous (jacobiGapRegularization δ) := by
  exact continuous_id.div (continuous_const.max (continuous_id.pow 2))
    (fun u => ne_of_gt ((sq_pos_of_pos hδ).trans_le (le_max_left _ _)))

lemma jacobiGapRegularization_eq_reciprocal (δ : ℝ) (hδ : 0 < δ) (u : ℝ)
    (hu : δ ≤ |u|) : jacobiGapRegularization δ u = 1 / u := by
  have hu0 : u ≠ 0 := by intro he; simp only [he, abs_zero] at hu; linarith
  have hs : δ ^ 2 ≤ u ^ 2 := by nlinarith only [sq_abs u, sq_le_sq₀ hδ.le (abs_nonneg u) |>.mpr hu]
  rw [jacobiGapRegularization, max_eq_right hs]
  field_simp

lemma positive_reciprocal_abs_sub_le (κ a b : ℝ) (hκ : 0 < κ) (ha : κ ≤ a) (hb : κ ≤ b) :
    |1 / a - 1 / b| ≤ (1 / κ ^ 2) * |a - b| := by
  have ha0 : 0 < a := hκ.trans_le ha
  have hb0 : 0 < b := hκ.trans_le hb
  have he : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have hp : κ ^ 2 ≤ a * b := by
    simpa only [pow_two] using mul_le_mul ha hb hκ.le ha0.le
  calc
    _ = |a - b| / (a * b) := by rw [he, abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
    _ ≤ |a - b| / κ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hκ) hp
    _ = _ := by ring

lemma jacobiGapRegularization_unit_bound (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : |u| ≤ 1) :
    |jacobiGapRegularization δ u| ≤ 1 / δ ^ 2 := by
  have hd : 0 < max (δ ^ 2) (u ^ 2) := (sq_pos_of_pos hδ).trans_le (le_max_left _ _)
  rw [jacobiGapRegularization, abs_div, abs_of_pos hd]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) (le_max_left _ _)).trans
    (div_le_div_of_nonneg_right hu (sq_nonneg δ))

lemma jacobiGapRegularization_unit_abs_sub_le (δ : ℝ) (hδ : 0 < δ) (u v : ℝ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |jacobiGapRegularization δ u - jacobiGapRegularization δ v| ≤
      (1 / δ ^ 2 + 2 / δ ^ 4) * |u - v| := by
  let A := max (δ ^ 2) (u ^ 2)
  let B := max (δ ^ 2) (v ^ 2)
  have hA : δ ^ 2 ≤ A := le_max_left _ _
  have hB : δ ^ 2 ≤ B := le_max_left _ _
  have hA0 : 0 < A := (sq_pos_of_pos hδ).trans_le hA
  have hden : |A - B| ≤ 2 * |u - v| := by
    have hm : |A - B| ≤ |u ^ 2 - v ^ 2| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, A, B, id_eq] using
        ((LipschitzWith.id.const_max (δ ^ 2)).dist_le_mul (u ^ 2) (v ^ 2))
    calc
      _ ≤ _ := hm
      _ = |u - v| * |u + v| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |u - v| * 2 := mul_le_mul_of_nonneg_left
        ((abs_add_le u v).trans (by linarith only [hu, hv])) (abs_nonneg _)
      _ = _ := by ring
  have hinv : |1 / A - 1 / B| ≤ (2 / δ ^ 4) * |u - v| := by
    calc
      _ ≤ (1 / (δ ^ 2) ^ 2) * |A - B| :=
        positive_reciprocal_abs_sub_le (δ ^ 2) A B (sq_pos_of_pos hδ) hA hB
      _ ≤ (1 / (δ ^ 2) ^ 2) * (2 * |u - v|) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = _ := by ring
  have he : u / A - v / B = (u - v) / A + v * (1 / A - 1 / B) := by ring
  change |u / A - v / B| ≤ _
  rw [he]
  calc
    _ ≤ |(u - v) / A| + |v * (1 / A - 1 / B)| := abs_add_le _ _
    _ = |u - v| / A + |v| * |1 / A - 1 / B| := by rw [abs_div, abs_of_pos hA0, abs_mul]
    _ ≤ |u - v| / δ ^ 2 + 1 * ((2 / δ ^ 4) * |u - v|) :=
      add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hA)
        (mul_le_mul hv hinv (abs_nonneg _) (by norm_num))
    _ = _ := by ring

end LaguerreGeneral.Internal
