module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.JacobiGapRegularization
import Mathlib.Tactic

/-! Bounded orthant-preserving spatial cutoffs of source equation (1).
The trace upper bound is uniform in both the spatial and gap cutoffs. -/

@[expose] public section

open Set
open scoped BigOperators NNReal

namespace LaguerreGeneral.Internal

def laguerreClip (R x : ℝ) : ℝ := max 0 (min R x)

lemma laguerreClip_lipschitz (R : ℝ) : LipschitzWith 1 (laguerreClip R) :=
  (LipschitzWith.id.const_min R).const_max 0

lemma laguerreClip_range (R x : ℝ) (hR : 0 ≤ R) :
    laguerreClip R x ∈ Icc (0 : ℝ) R := by
  exact ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

lemma laguerreClip_of_nonpos (R x : ℝ) (hx : x ≤ 0) : laguerreClip R x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans hx)

lemma laguerreClip_eq_self (R x : ℝ) (hx : x ∈ Icc (0 : ℝ) R) :
    laguerreClip R x = x := by
  rw [laguerreClip, min_eq_right hx.2, max_eq_right hx.1]

lemma laguerre_clipped_gap_bound (R x y : ℝ) (hR : 0 ≤ R) :
    |laguerreClip R x - laguerreClip R y| ≤ R := by
  have hx := laguerreClip_range R x hR
  have hy := laguerreClip_range R y hR
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

lemma laguerreGapRegularization_bound (R δ u : ℝ) (hδ : 0 < δ) (hu : |u| ≤ R) :
    |jacobiGapRegularization δ u| ≤ R / δ ^ 2 := by
  have hd : 0 < max (δ ^ 2) (u ^ 2) := (sq_pos_of_pos hδ).trans_le (le_max_left _ _)
  rw [jacobiGapRegularization, abs_div, abs_of_pos hd]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) (le_max_left _ _)).trans
    (div_le_div_of_nonneg_right hu (sq_nonneg δ))

lemma laguerreGapRegularization_abs_sub_le (R δ u v : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |jacobiGapRegularization δ u - jacobiGapRegularization δ v| ≤
      (1 / δ ^ 2 + 2 * R ^ 2 / δ ^ 4) * |u - v| := by
  let A := max (δ ^ 2) (u ^ 2)
  let B := max (δ ^ 2) (v ^ 2)
  have hA : δ ^ 2 ≤ A := le_max_left _ _
  have hB : δ ^ 2 ≤ B := le_max_left _ _
  have hA0 : 0 < A := (sq_pos_of_pos hδ).trans_le hA
  have hden : |A - B| ≤ (2 * R) * |u - v| := by
    have hm : |A - B| ≤ |u ^ 2 - v ^ 2| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, A, B, id_eq] using
        ((LipschitzWith.id.const_max (δ ^ 2)).dist_le_mul (u ^ 2) (v ^ 2))
    calc
      _ ≤ _ := hm
      _ = |u - v| * |u + v| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |u - v| * (2 * R) := mul_le_mul_of_nonneg_left
        ((abs_add_le u v).trans (by linarith only [hu, hv])) (abs_nonneg _)
      _ = _ := by ring
  have hinv : |1 / A - 1 / B| ≤ (2 * R / δ ^ 4) * |u - v| := by
    calc
      _ ≤ (1 / (δ ^ 2) ^ 2) * |A - B| :=
        positive_reciprocal_abs_sub_le (δ ^ 2) A B (sq_pos_of_pos hδ) hA hB
      _ ≤ (1 / (δ ^ 2) ^ 2) * ((2 * R) * |u - v|) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = _ := by ring
  have he : u / A - v / B = (u - v) / A + v * (1 / A - 1 / B) := by ring
  change |u / A - v / B| ≤ _
  rw [he]
  calc
    _ ≤ |(u - v) / A| + |v * (1 / A - 1 / B)| := abs_add_le _ _
    _ = |u - v| / A + |v| * |1 / A - 1 / B| := by rw [abs_div, abs_of_pos hA0, abs_mul]
    _ ≤ |u - v| / δ ^ 2 + R * ((2 * R / δ ^ 4) * |u - v|) :=
      add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hA)
        (mul_le_mul hv hinv (abs_nonneg _) hR)
    _ = _ := by ring

noncomputable def laguerreDriftRegularization (n : ℕ) (d θ R δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * θ * (d / 2 + ∑ j ∈ Finset.univ.erase i, 2 * laguerreClip R (z i) *
    jacobiGapRegularization δ (laguerreClip R (z i) - laguerreClip R (z j)))

lemma laguerreDriftRegularization_lower_exterior (n : ℕ) (d θ R δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) (hi : z i ≤ 0) :
    laguerreDriftRegularization n d θ R δ z i = θ * d := by
  simp only [laguerreDriftRegularization, laguerreClip_of_nonpos R _ hi,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  ring

lemma laguerreDriftRegularization_eq_source (n : ℕ) (d θ R δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Icc (0 : ℝ) R)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) :
    laguerreDriftRegularization n d θ R δ z = laguerreItoDrift n d θ z := by
  funext i
  simp only [laguerreDriftRegularization, laguerreItoDrift, laguerreClip_eq_self R _ (hz _)]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [jacobiGapRegularization_eq_reciprocal δ hδ _ (hgap i j (Finset.mem_erase.mp hj).1.symm)]
  ring

lemma laguerre_regularized_interaction_pair (δ u v : ℝ) :
    2 * u * jacobiGapRegularization δ (u - v) +
      2 * v * jacobiGapRegularization δ (v - u) =
      2 * ((u - v) ^ 2 / max (δ ^ 2) ((u - v) ^ 2)) := by
  rw [show v - u = -(u - v) by ring, jacobiGapRegularization_neg]
  simp only [jacobiGapRegularization]
  ring

lemma laguerre_regularized_interaction_pair_le (δ u v : ℝ) (hδ : 0 < δ) :
    2 * u * jacobiGapRegularization δ (u - v) +
      2 * v * jacobiGapRegularization δ (v - u) ≤ 2 := by
  rw [laguerre_regularized_interaction_pair]
  have hd : 0 < max (δ ^ 2) ((u - v) ^ 2) :=
    (sq_pos_of_pos hδ).trans_le (le_max_left _ _)
  have h := (div_le_one hd).mpr (le_max_right (δ ^ 2) ((u - v) ^ 2))
  linarith only [h]

lemma laguerreDriftRegularization_sum_le (n : ℕ) (d θ R δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (z : Fin n → ℝ) :
    (∑ i, laguerreDriftRegularization n d θ R δ z i) ≤
      laguerreTraceDimension n d θ := by
  have hs : (∑ i, ∑ j ∈ Finset.univ.erase i, 2 * laguerreClip R (z i) *
      jacobiGapRegularization δ (laguerreClip R (z i) - laguerreClip R (z j))) ≤
      (n : ℝ) * ((n : ℝ) - 1) := by
    rw [sum_erase_eq_sum_lt_pair_generic]
    calc
      _ ≤ ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          laguerre_regularized_interaction_pair_le δ _ _ hδ
      _ = _ := by
        have hc := two_mul_sum_lt_const (Finset.univ : Finset (Fin n)) (1 : ℝ)
        simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hc
        simpa only [Finset.mul_sum, mul_one] using hc.symm
  simp only [laguerreDriftRegularization, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum] at hs
  calc
    _ ≤ 2 * θ * ((n : ℝ) * (d / 2) + (n : ℝ) * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hs) (by positivity)
    _ = _ := by unfold laguerreTraceDimension; ring

end LaguerreGeneral.Internal
