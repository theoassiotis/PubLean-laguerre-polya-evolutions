module

public import LaguerreEvolution.Internal.JacobiGapRegularization
import Mathlib.Tactic

/-! Literal globally clipped regularization of the source Jacobi drift.
All global coefficient bounds are produced from the scalar cutoff estimates. -/

@[expose] public section

open Set
open scoped BigOperators NNReal

namespace LaguerreGeneral.Internal

noncomputable def jacobiDriftRegularization (n : ℕ) (a b θ δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * θ * (a - (a + b) * jacobiUnitClip (z i) +
    ∑ j ∈ Finset.univ.erase i, 2 * jacobiClippedVariance (z i) *
      jacobiGapRegularization δ (jacobiUnitClip (z i) - jacobiUnitClip (z j)))

lemma jacobi_clipped_gap_abs_le_one (x y : ℝ) :
    |jacobiUnitClip x - jacobiUnitClip y| ≤ 1 := by
  have hx := jacobiUnitClip_range x
  have hy := jacobiUnitClip_range y
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

lemma jacobi_clipped_interaction_bound (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    |2 * jacobiClippedVariance x *
      jacobiGapRegularization δ (jacobiUnitClip x - jacobiUnitClip y)| ≤ 2 / δ ^ 2 := by
  have hq := jacobiClippedVariance_range x
  have hr := jacobiGapRegularization_unit_bound δ hδ
    (jacobiUnitClip x - jacobiUnitClip y) (jacobi_clipped_gap_abs_le_one x y)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hq.1]
  calc
    _ ≤ 2 * 1 * (1 / δ ^ 2) :=
      mul_le_mul (by linarith only [hq.2]) hr (abs_nonneg _) (by norm_num)
    _ = _ := by ring

lemma jacobi_clipped_interaction_abs_sub_le (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (x y : Fin n → ℝ) (i j : Fin n) :
    |2 * jacobiClippedVariance (x i) *
        jacobiGapRegularization δ (jacobiUnitClip (x i) - jacobiUnitClip (x j)) -
      2 * jacobiClippedVariance (y i) *
        jacobiGapRegularization δ (jacobiUnitClip (y i) - jacobiUnitClip (y j))| ≤
      (6 / δ ^ 2 + 8 / δ ^ 4) * dist x y := by
  let qx := jacobiClippedVariance (x i)
  let qy := jacobiClippedVariance (y i)
  let ux := jacobiUnitClip (x i) - jacobiUnitClip (x j)
  let uy := jacobiUnitClip (y i) - jacobiUnitClip (y j)
  let rx := jacobiGapRegularization δ ux
  let ry := jacobiGapRegularization δ uy
  have hq0 : 0 ≤ qx := (jacobiClippedVariance_range (x i)).1
  have hq1 : qx ≤ 1 := by have h := (jacobiClippedVariance_range (x i)).2; linarith
  have hcd (k : Fin n) : |jacobiUnitClip (x k) - jacobiUnitClip (y k)| ≤ dist x y := by
    have ht : |jacobiUnitClip (x k) - jacobiUnitClip (y k)| ≤ dist (x k) (y k) := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        jacobiUnitClip_lipschitz.dist_le_mul (x k) (y k)
    exact ht.trans (dist_le_pi_dist x y k)
  have hud : |ux - uy| ≤ 2 * dist x y := by
    have he : ux - uy = (jacobiUnitClip (x i) - jacobiUnitClip (y i)) -
        (jacobiUnitClip (x j) - jacobiUnitClip (y j)) := by dsimp only [ux,uy]; ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [hcd i, hcd j])
  have hrd : |rx - ry| ≤ (1 / δ ^ 2 + 2 / δ ^ 4) * (2 * dist x y) :=
    (jacobiGapRegularization_unit_abs_sub_le δ hδ ux uy
      (jacobi_clipped_gap_abs_le_one (x i) (x j))
      (jacobi_clipped_gap_abs_le_one (y i) (y j))).trans
        (mul_le_mul_of_nonneg_left hud (by positivity))
  have hrb : |ry| ≤ 1 / δ ^ 2 := jacobiGapRegularization_unit_bound δ hδ uy
    (jacobi_clipped_gap_abs_le_one (y i) (y j))
  have hqd : |qx - qy| ≤ dist x y := by
    have ht : |qx - qy| ≤ dist (x i) (y i) := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, qx, qy] using
        jacobiClippedVariance_lipschitz.dist_le_mul (x i) (y i)
    exact ht.trans (dist_le_pi_dist x y i)
  have he : 2 * qx * rx - 2 * qy * ry = 2 * (qx * (rx - ry) + (qx - qy) * ry) := by ring
  change |2 * qx * rx - 2 * qy * ry| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (|qx * (rx - ry)| + |(qx - qy) * ry|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ = 2 * (qx * |rx - ry| + |qx - qy| * |ry|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    _ ≤ 2 * (1 * ((1 / δ ^ 2 + 2 / δ ^ 4) * (2 * dist x y)) + dist x y * (1 / δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hq1 hrd (abs_nonneg _) (by norm_num))
        (mul_le_mul hqd hrb (abs_nonneg _) (dist_nonneg))) (by norm_num)
    _ = _ := by ring

lemma jacobiDriftRegularization_bound (n : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (i : Fin n) :
    ‖jacobiDriftRegularization n a b θ δ z i‖ ≤
      2 * |θ| * (|a| + |a + b| + 2 * n / δ ^ 2) := by
  have hc : |jacobiUnitClip (z i)| ≤ 1 := by
    rw [abs_of_nonneg (jacobiUnitClip_range (z i)).1]
    exact (jacobiUnitClip_range (z i)).2
  have hs : |∑ j ∈ Finset.univ.erase i, 2 * jacobiClippedVariance (z i) *
      jacobiGapRegularization δ (jacobiUnitClip (z i) - jacobiUnitClip (z j))| ≤ 2 * n / δ ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |2 * jacobiClippedVariance (z i) *
          jacobiGapRegularization δ (jacobiUnitClip (z i) - jacobiUnitClip (z j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, 2 / δ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset i Finset.univ) (by intros; positivity) |>.trans' (Finset.sum_le_sum
          (fun j _ => jacobi_clipped_interaction_bound δ hδ (z i) (z j)))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  rw [Real.norm_eq_abs,jacobiDriftRegularization,abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ |a - (a + b) * jacobiUnitClip (z i)| + _ := abs_add_le _ _
    _ ≤ (|a| + |(a + b) * jacobiUnitClip (z i)|) + 2 * n / δ ^ 2 :=
      add_le_add (abs_sub _ _) hs
    _ ≤ _ := by rw [abs_mul]; nlinarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg (a+b))]

lemma jacobiDriftRegularization_lipschitz (n : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ) (i : Fin n) :
    LipschitzWith (Real.toNNReal (2 * |θ| * (|a + b| + n * (6 / δ ^ 2 + 8 / δ ^ 4))))
      (fun z => jacobiDriftRegularization n a b θ δ z i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  let F := fun z : Fin n → ℝ => ∑ j ∈ Finset.univ.erase i, 2 * jacobiClippedVariance (z i) *
    jacobiGapRegularization δ (jacobiUnitClip (z i) - jacobiUnitClip (z j))
  have hs : |F x - F y| ≤ n * (6 / δ ^ 2 + 8 / δ ^ 4) * dist x y := by
    dsimp only [F]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |2 * jacobiClippedVariance (x i) *
          jacobiGapRegularization δ (jacobiUnitClip (x i) - jacobiUnitClip (x j)) -
        2 * jacobiClippedVariance (y i) *
          jacobiGapRegularization δ (jacobiUnitClip (y i) - jacobiUnitClip (y j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (6 / δ ^ 2 + 8 / δ ^ 4) * dist x y :=
        (Finset.sum_le_sum (fun j _ => jacobi_clipped_interaction_abs_sub_le n δ hδ x y i j)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) (by intros; positivity))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hc : |jacobiUnitClip (x i) - jacobiUnitClip (y i)| ≤ dist x y := by
    have ht : |jacobiUnitClip (x i) - jacobiUnitClip (y i)| ≤ dist (x i) (y i) := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        jacobiUnitClip_lipschitz.dist_le_mul (x i) (y i)
    exact ht.trans (dist_le_pi_dist x y i)
  have he : jacobiDriftRegularization n a b θ δ x i - jacobiDriftRegularization n a b θ δ y i =
      2 * θ * (-(a + b) * (jacobiUnitClip (x i) - jacobiUnitClip (y i)) + (F x - F y)) := by
    dsimp only [jacobiDriftRegularization,F]; ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * |θ| * (|-(a+b) * (jacobiUnitClip (x i) - jacobiUnitClip (y i))| + |F x - F y|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ 2 * |θ| * (|a+b| * dist x y + n * (6 / δ ^ 2 + 8 / δ ^ 4) * dist x y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) hs
    _ = _ := by ring

lemma jacobiDriftRegularization_lower_exterior (n : ℕ) (a b θ δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) (hi : z i ≤ 0) :
    jacobiDriftRegularization n a b θ δ z i = 2 * θ * a := by
  simp only [jacobiDriftRegularization,jacobiUnitClip_zero_of_nonpos (z i) hi,
    jacobiClippedVariance_zero_outside (z i) (Or.inl hi),mul_zero,zero_mul,
    Finset.sum_const_zero,sub_zero,add_zero]

lemma jacobiDriftRegularization_upper_exterior (n : ℕ) (a b θ δ : ℝ)
    (z : Fin n → ℝ) (i : Fin n) (hi : 1 ≤ z i) :
    jacobiDriftRegularization n a b θ δ z i = -(2 * θ * b) := by
  simp only [jacobiDriftRegularization,jacobiUnitClip_one_of_one_le (z i) hi,
    jacobiClippedVariance_zero_outside (z i) (Or.inr hi),mul_one,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero]
  ring

lemma jacobiDriftRegularization_eq_source (n : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i - z j|) (i : Fin n) :
    jacobiDriftRegularization n a b θ δ z i = jacobiItoDrift n a b θ z i := by
  have hc (j : Fin n) := jacobiUnitClip_eq_on_cube (z j) ⟨hz.1 j,hz.2 j⟩
  rw [jacobiDriftRegularization,jacobiItoDrift,hc i]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
  rw [hc j,jacobiClippedVariance_eq_on_cube (z i) ⟨hz.1 i,hz.2 i⟩,
    jacobiGapRegularization_eq_reciprocal δ hδ (z i-z j) (hgap i j hij)]
  ring

end LaguerreGeneral.Internal
