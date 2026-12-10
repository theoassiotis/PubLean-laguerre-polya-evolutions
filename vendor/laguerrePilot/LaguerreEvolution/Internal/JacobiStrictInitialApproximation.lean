module

public import LaguerreEvolution.Internal.StrictCubeApproximation
import Mathlib.Tactic

/-! Literal fast strict initial states for a fixed weak ordered cube state. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace LaguerreGeneral.Internal

noncomputable def jacobiStrictInitialState (n : ℕ) (x : orderedUnitCube n) (k : ℕ) : Fin n → ℝ :=
  orderedCubeStrictApprox n x ((1/16 : ℝ)^k)

noncomputable def jacobiStrictInitialGap (n k : ℕ) : ℝ := (1/16 : ℝ)^k / ((n : ℝ)+1)

lemma jacobiStrictInitialGap_pos (n k : ℕ) : 0 < jacobiStrictInitialGap n k := by
  unfold jacobiStrictInitialGap
  positivity

lemma jacobiStrictInitialGap_le_one (n k : ℕ) : jacobiStrictInitialGap n k ≤ 1 := by
  unfold jacobiStrictInitialGap
  apply (div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr
  exact (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/16) (by norm_num : (1/16 : ℝ) ≤ 1)).trans
    (by linarith only [Nat.cast_nonneg (α:=ℝ) n])

lemma jacobiStrictInitialState_mem (n : ℕ) (x : orderedUnitCube n) (k : ℕ) :
    jacobiStrictInitialState n x k ∈ strictOrderedUnitCube n :=
  orderedCubeStrictApprox_mem n x _ (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

lemma orderedCubeStrictApprox_gap (n : ℕ) (x : orderedUnitCube n) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (i j : Fin n) (hij : i ≠ j) :
    ε/((n : ℝ)+1) ≤ |orderedCubeStrictApprox n x ε i-orderedCubeStrictApprox n x ε j| := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hforward (i j : Fin n) (hij : i < j) :
      ε/((n : ℝ)+1) ≤ orderedCubeStrictApprox n x ε j-orderedCubeStrictApprox n x ε i := by
    have hx := x.property.1 hij.le
    have hji : (1 : ℝ) ≤ (j.val : ℝ)-i.val := by
      have hh : i.val+1 ≤ j.val := Nat.succ_le_of_lt hij
      exact_mod_cast (show (1 : ℤ) ≤ (j.val : ℤ)-i.val by omega)
    have hg : 1/((n : ℝ)+1) ≤ (j.val : ℝ)/((n : ℝ)+1)-(i.val : ℝ)/((n : ℝ)+1) := by
      simpa only [sub_div] using div_le_div_of_nonneg_right hji hn.le
    have hm := mul_le_mul_of_nonneg_left hg hε.le
    simp only [mul_one_div] at hm
    have hx' := mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hx)
    dsimp only [orderedCubeStrictApprox]
    nlinarith only [hm,hx']
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hforward i j h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (hforward j i h).trans (le_abs_self _)

lemma jacobiStrictInitialState_gap (n : ℕ) (x : orderedUnitCube n) (k : ℕ)
    (i j : Fin n) (hij : i ≠ j) :
    jacobiStrictInitialGap n k ≤ |jacobiStrictInitialState n x k i-jacobiStrictInitialState n x k j| :=
  orderedCubeStrictApprox_gap n x _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) i j hij

lemma orderedCubeStrictApprox_l1 (n : ℕ) (x : orderedUnitCube n) (ε : ℝ)
    (hε : 0 ≤ ε) : (∑ i,|orderedCubeStrictApprox n x ε i-x.val i|) ≤ n*ε := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hb (i : Fin n) : |(i.val : ℝ)/((n : ℝ)+1)-x.val i| ≤ 1 := by
    have hi0 : 0 ≤ (i.val : ℝ)/((n : ℝ)+1) := by positivity
    have hi1 : (i.val : ℝ)/((n : ℝ)+1) ≤ 1 := by
      apply (div_le_one hn).mpr
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.is_lt
      linarith
    have hx0 : (0 : ℝ) ≤ x.val i := x.property.2.1 i
    have hx1 : x.val i ≤ (1 : ℝ) := x.property.2.2 i
    exact abs_le.mpr ⟨by linarith only [hi0,hx1],by linarith only [hi1,hx0]⟩
  have he (i : Fin n) : orderedCubeStrictApprox n x ε i-x.val i =
      ε*((i.val : ℝ)/((n : ℝ)+1)-x.val i) := by dsimp only [orderedCubeStrictApprox]; ring
  calc
    _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ => by
      rw [he,abs_mul,abs_of_nonneg hε]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb i) hε
    _ = _ := by simp

lemma jacobiStrictInitialState_l1 (n : ℕ) (x : orderedUnitCube n) (k : ℕ) :
    (∑ i,|jacobiStrictInitialState n x k i-x.val i|) ≤ n*(1/16 : ℝ)^k :=
  orderedCubeStrictApprox_l1 n x _ (by positivity)

lemma jacobiStrictInitialState_adjacent_l1 (n : ℕ) (x : orderedUnitCube n) (k : ℕ) :
    (∑ i,|jacobiStrictInitialState n x (k+1) i-jacobiStrictInitialState n x k i|) ≤
      2*n*(1/16 : ℝ)^k := by
  have h := (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    abs_sub_le (jacobiStrictInitialState n x (k+1) i) (x.val i) (jacobiStrictInitialState n x k i))
  rw [Finset.sum_add_distrib] at h
  have hr : (∑ i,|x.val i-jacobiStrictInitialState n x k i|) =
      (∑ i,|jacobiStrictInitialState n x k i-x.val i|) := by simp only [abs_sub_comm]
  rw [hr] at h
  have h1 := jacobiStrictInitialState_l1 n x (k+1)
  have h0 := jacobiStrictInitialState_l1 n x k
  rw [pow_succ] at h1
  nlinarith only [h,h1,h0,Nat.cast_nonneg (α:=ℝ) n,pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/16) k]

lemma tendsto_jacobiStrictInitialState (n : ℕ) (x : orderedUnitCube n) :
    Tendsto (jacobiStrictInitialState n x) atTop (𝓝 x.val) :=
  (tendsto_orderedCubeStrictApprox n x).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma eventually_jacobi_strict_initial_rate (n : ℕ) :
    ∀ᶠ k in atTop, 2*n*(1/16 : ℝ)^k ≤ (3/4 : ℝ)^k := by
  have ht : Tendsto (fun k : ℕ => (2*(n : ℝ))*(1/12 : ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/12)
        (by norm_num : (1/12 : ℝ) < 1)).const_mul (2*(n : ℝ))
  filter_upwards [(tendsto_order.mp ht).2 1 (by norm_num)] with k hk
  have he : (1/16 : ℝ)^k = (1/12 : ℝ)^k*(3/4 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  rw [he,mul_assoc]
  simpa only [one_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hk.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) k)

end LaguerreGeneral.Internal
