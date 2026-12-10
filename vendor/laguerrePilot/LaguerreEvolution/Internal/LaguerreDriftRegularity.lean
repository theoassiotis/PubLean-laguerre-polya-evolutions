module

public import LaguerreEvolution.Internal.LaguerreClippedCoefficients
import Mathlib.Tactic

/-! Global bounds for the literal spatial/gap regularization of Laguerre
drift. These are coefficient results, without a stochastic existence gate. -/

@[expose] public section

open Set
open scoped BigOperators NNReal

namespace LaguerreGeneral.Internal

lemma laguerre_clipped_interaction_bound (R δ x y : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    |2 * laguerreClip R x * jacobiGapRegularization δ
      (laguerreClip R x - laguerreClip R y)| ≤ 2 * R ^ 2 / δ ^ 2 := by
  have hq := laguerreClip_range R x hR
  have hr := laguerreGapRegularization_bound R δ
    (laguerreClip R x - laguerreClip R y) hδ (laguerre_clipped_gap_bound R x y hR)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hq.1]
  calc
    _ ≤ 2 * R * (R / δ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq.2 (by norm_num)) hr (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma laguerre_clipped_interaction_abs_sub_le (n : ℕ) (R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) (x y : Fin n → ℝ) (i j : Fin n) :
    |2 * laguerreClip R (x i) *
        jacobiGapRegularization δ (laguerreClip R (x i) - laguerreClip R (x j)) -
      2 * laguerreClip R (y i) *
        jacobiGapRegularization δ (laguerreClip R (y i) - laguerreClip R (y j))| ≤
      (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4) * dist x y := by
  let qx := laguerreClip R (x i)
  let qy := laguerreClip R (y i)
  let ux := laguerreClip R (x i) - laguerreClip R (x j)
  let uy := laguerreClip R (y i) - laguerreClip R (y j)
  let rx := jacobiGapRegularization δ ux
  let ry := jacobiGapRegularization δ uy
  have hq0 : 0 ≤ qx := (laguerreClip_range R (x i) hR).1
  have hq1 : qx ≤ R := (laguerreClip_range R (x i) hR).2
  have hcd (k : Fin n) : |laguerreClip R (x k) - laguerreClip R (y k)| ≤ dist x y := by
    have ht : |laguerreClip R (x k) - laguerreClip R (y k)| ≤ dist (x k) (y k) := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (laguerreClip_lipschitz R).dist_le_mul (x k) (y k)
    exact ht.trans (dist_le_pi_dist x y k)
  have hud : |ux - uy| ≤ 2 * dist x y := by
    have he : ux - uy = (laguerreClip R (x i) - laguerreClip R (y i)) -
        (laguerreClip R (x j) - laguerreClip R (y j)) := by dsimp only [ux,uy]; ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [hcd i, hcd j])
  have hrd : |rx - ry| ≤ (1 / δ ^ 2 + 2 * R ^ 2 / δ ^ 4) * (2 * dist x y) :=
    (laguerreGapRegularization_abs_sub_le R δ ux uy hR hδ
      (laguerre_clipped_gap_bound R (x i) (x j) hR)
      (laguerre_clipped_gap_bound R (y i) (y j) hR)).trans
        (mul_le_mul_of_nonneg_left hud (by positivity))
  have hrb : |ry| ≤ R / δ ^ 2 := laguerreGapRegularization_bound R δ uy hδ
    (laguerre_clipped_gap_bound R (y i) (y j) hR)
  have he : 2 * qx * rx - 2 * qy * ry = 2 * (qx * (rx - ry) + (qx - qy) * ry) := by ring
  change |2 * qx * rx - 2 * qy * ry| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (|qx * (rx - ry)| + |(qx - qy) * ry|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ = 2 * (qx * |rx - ry| + |qx - qy| * |ry|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    _ ≤ 2 * (R * ((1 / δ ^ 2 + 2 * R ^ 2 / δ ^ 4) * (2 * dist x y)) + dist x y * (R / δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hq1 hrd (abs_nonneg _) hR)
        (mul_le_mul (hcd i) hrb (abs_nonneg _) (dist_nonneg))) (by norm_num)
    _ = _ := by ring

lemma laguerreDriftRegularization_bound (n : ℕ) (d θ R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) (z : Fin n → ℝ) (i : Fin n) :
    ‖laguerreDriftRegularization n d θ R δ z i‖ ≤
      2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2) := by
  have hs : |∑ j ∈ Finset.univ.erase i, 2 * laguerreClip R (z i) *
      jacobiGapRegularization δ (laguerreClip R (z i) - laguerreClip R (z j))| ≤
      2 * n * R ^ 2 / δ ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |2 * laguerreClip R (z i) *
          jacobiGapRegularization δ (laguerreClip R (z i) - laguerreClip R (z j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, 2 * R ^ 2 / δ ^ 2 :=
        (Finset.sum_le_sum fun j _ => laguerre_clipped_interaction_bound R δ (z i) (z j) hR hδ).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) (by intros; positivity))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [Real.norm_eq_abs, laguerreDriftRegularization, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ |d / 2| + |∑ j ∈ Finset.univ.erase i, 2 * laguerreClip R (z i) *
        jacobiGapRegularization δ (laguerreClip R (z i) - laguerreClip R (z j))| := abs_add_le _ _
    _ ≤ _ := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; exact add_le_add (le_refl _) hs

lemma laguerreDriftRegularization_lipschitz (n : ℕ) (d θ R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)))
      (laguerreDriftRegularization n d θ R δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by positivity)]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  have hs : |∑ j ∈ Finset.univ.erase i,
      (2 * laguerreClip R (x i) * jacobiGapRegularization δ (laguerreClip R (x i) - laguerreClip R (x j)) -
        2 * laguerreClip R (y i) * jacobiGapRegularization δ (laguerreClip R (y i) - laguerreClip R (y j)))| ≤
      n * ((6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4) * dist x y) := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |2 * laguerreClip R (x i) *
          jacobiGapRegularization δ (laguerreClip R (x i) - laguerreClip R (x j)) -
        2 * laguerreClip R (y i) * jacobiGapRegularization δ (laguerreClip R (y i) - laguerreClip R (y j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4) * dist x y :=
        (Finset.sum_le_sum fun j _ => laguerre_clipped_interaction_abs_sub_le n R δ hR hδ x y i j).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) (by intros; positivity))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : laguerreDriftRegularization n d θ R δ x i - laguerreDriftRegularization n d θ R δ y i =
      2 * θ * ∑ j ∈ Finset.univ.erase i,
        (2 * laguerreClip R (x i) * jacobiGapRegularization δ (laguerreClip R (x i) - laguerreClip R (x j)) -
          2 * laguerreClip R (y i) * jacobiGapRegularization δ (laguerreClip R (y i) - laguerreClip R (y j))) := by
    rw [Finset.sum_sub_distrib]
    unfold laguerreDriftRegularization
    ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end LaguerreGeneral.Internal
