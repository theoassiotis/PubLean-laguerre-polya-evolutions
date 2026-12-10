module

public import LaguerreEvolution.Internal.JacobiDriftComparison
import Mathlib.Tactic

/-! Finite weighted-trace algebra for the literal source Jacobi drift.
These statements concern strict ordered cube points only; no stochastic
integrability or entrance construction is asserted here. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def jacobiPositivePairRatio (u v : ℝ) : ℝ :=
  (u * (1 - u) + v * (1 - v)) / |u - v|

def jacobiTraceWeight {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) + 1

noncomputable def jacobiPairTrace (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), jacobiPositivePairRatio (x i) (x j)

noncomputable def jacobiWeightedPairTrace (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (jacobiTraceWeight j - jacobiTraceWeight i) * jacobiPositivePairRatio (x i) (x j)

noncomputable def jacobiTraceRegular (n : ℕ) (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, jacobiTraceWeight i * (a - (a + b) * x i +
    ∑ j ∈ Finset.univ.erase i, (1 - x i - x j))

lemma jacobiPositivePairRatio_symm (u v : ℝ) :
    jacobiPositivePairRatio u v = jacobiPositivePairRatio v u := by
  simp only [jacobiPositivePairRatio, abs_sub_comm u v, add_comm]

lemma jacobiPositivePairRatio_nonneg (u v : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ jacobiPositivePairRatio u v := by
  exact div_nonneg (add_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))) (abs_nonneg _)

lemma jacobiPositivePairRatio_of_lt (u v : ℝ) (huv : u < v) :
    jacobiPositivePairRatio u v = (u * (1 - u) + v * (1 - v)) / (v - u) := by
  rw [jacobiPositivePairRatio, abs_of_neg (sub_neg.mpr huv), neg_sub]

lemma jacobi_interaction_decomposition (u v : ℝ) (hne : u ≠ v) :
    2 * u * (1 - u) / (u - v) =
      (u * (1 - u) + v * (1 - v)) / (u - v) + (1 - u - v) := by
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

lemma jacobi_regular_pair_abs_le (u v : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |1 - u - v| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

lemma jacobi_interaction_abs_le (u v : ℝ) (hne : u ≠ v)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |2 * u * (1 - u) / (u - v)| ≤ jacobiPositivePairRatio u v + 1 := by
  rw [jacobi_interaction_decomposition u v hne]
  have hq : 0 ≤ u * (1 - u) + v * (1 - v) :=
    add_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
      (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))
  calc
    _ ≤ |(u * (1 - u) + v * (1 - v)) / (u - v)| + |1 - u - v| := abs_add_le _ _
    _ ≤ jacobiPositivePairRatio u v + 1 := by
      rw [abs_div, abs_of_nonneg hq]
      exact add_le_add (le_refl _) (jacobi_regular_pair_abs_le u v hu hv)

lemma jacobiItoDrift_abs_le_pair_row (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (i : Fin n) :
    |jacobiItoDrift n a b θ x i| ≤ 2 * |θ| * (|a| + |a + b| +
      ∑ j ∈ Finset.univ.erase i, (jacobiPositivePairRatio (x i) (x j) + 1)) := by
  have hm : |(a + b) * x i| ≤ |a + b| := by
    rw [abs_mul, abs_of_nonneg (hxcube.1 i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hxcube.2 i)
  have hs : |∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)| ≤
      ∑ j ∈ Finset.univ.erase i, (jacobiPositivePairRatio (x i) (x j) + 1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
      jacobi_interaction_abs_le _ _ (hx.ne (Finset.mem_erase.mp hj).1.symm)
        ⟨hxcube.1 i, hxcube.2 i⟩ ⟨hxcube.1 j, hxcube.2 j⟩)
  rw [jacobiItoDrift, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add_right hm _)) hs)

lemma jacobiTraceWeight_nonneg {n : ℕ} (i : Fin n) : 0 ≤ jacobiTraceWeight i := by
  unfold jacobiTraceWeight
  positivity

lemma jacobiTraceWeight_sub_ge_one {n : ℕ} (i j : Fin n) (hij : i < j) :
    1 ≤ jacobiTraceWeight j - jacobiTraceWeight i := by
  have h : i.val + 1 ≤ j.val := hij
  have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  dsimp only [jacobiTraceWeight]
  linarith

lemma jacobi_weighted_interaction_pair (u v wi wj : ℝ) (huv : u < v) :
    wi * (2 * u * (1 - u) / (u - v)) + wj * (2 * v * (1 - v) / (v - u)) =
      (wi + wj) * (1 - u - v) + (wj - wi) * jacobiPositivePairRatio u v := by
  rw [jacobiPositivePairRatio_of_lt u v huv]
  have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv.ne
  have h2 : v - u ≠ 0 := sub_ne_zero.mpr huv.ne.symm
  field_simp
  ring

lemma jacobi_weighted_interaction_sum (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      jacobiTraceWeight i * (2 * x i * (1 - x i) / (x i - x j))) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, jacobiTraceWeight i * (1 - x i - x j)) +
        jacobiWeightedPairTrace n x := by
  unfold jacobiWeightedPairTrace
  rw [sum_erase_eq_sum_lt_pair_generic, sum_erase_eq_sum_lt_pair_generic,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [jacobi_weighted_interaction_pair _ _ _ _ (hx (Finset.mem_filter.mp hj).2)]
  ring

lemma jacobiItoDrift_weighted_sum (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) :
    (∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ x i) =
      2 * θ * (jacobiTraceRegular n a b x + jacobiWeightedPairTrace n x) := by
  have hid (i : Fin n) : jacobiTraceWeight i * jacobiItoDrift n a b θ x i =
      2 * θ * (jacobiTraceWeight i * (a - (a + b) * x i) +
        ∑ j ∈ Finset.univ.erase i,
          jacobiTraceWeight i * (2 * x i * (1 - x i) / (x i - x j))) := by
    unfold jacobiItoDrift
    rw [← Finset.mul_sum]
    ring
  simp_rw [hid]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, jacobi_weighted_interaction_sum n x hx]
  unfold jacobiTraceRegular
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

lemma jacobiPairTrace_nonneg (n : ℕ) (x : Fin n → ℝ)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) : 0 ≤ jacobiPairTrace n x := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    jacobiPositivePairRatio_nonneg _ _ ⟨hxcube.1 i, hxcube.2 i⟩ ⟨hxcube.1 j, hxcube.2 j⟩

lemma jacobiPairTrace_le_weighted (n : ℕ) (x : Fin n → ℝ)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    jacobiPairTrace n x ≤ jacobiWeightedPairTrace n x := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  exact le_mul_of_one_le_left (jacobiPositivePairRatio_nonneg _ _
    ⟨hxcube.1 i, hxcube.2 i⟩ ⟨hxcube.1 j, hxcube.2 j⟩)
    (jacobiTraceWeight_sub_ge_one i j (Finset.mem_filter.mp hj).2)

lemma jacobi_pair_ratio_double_sum (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, jacobiPositivePairRatio (x i) (x j)) =
      2 * jacobiPairTrace n x := by
  rw [sum_erase_eq_sum_lt_pair_generic]
  unfold jacobiPairTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [jacobiPositivePairRatio_symm (x j) (x i)]
  ring

lemma jacobi_erase_sum_one_le (n : ℕ) (i : Fin n) :
    (∑ _j ∈ Finset.univ.erase i, (1 : ℝ)) ≤ n := by
  calc
    _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        (by intros; positivity)
    _ = n := by simp

lemma jacobi_regular_row_abs_le (n : ℕ) (a b : ℝ) (x : Fin n → ℝ)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (i : Fin n) :
    |a - (a + b) * x i + ∑ j ∈ Finset.univ.erase i, (1 - x i - x j)| ≤
      |a| + |a + b| + n := by
  have hm : |(a + b) * x i| ≤ |a + b| := by
    rw [abs_mul, abs_of_nonneg (hxcube.1 i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hxcube.2 i)
  have hs : |∑ j ∈ Finset.univ.erase i, (1 - x i - x j)| ≤ n :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      jacobi_regular_pair_abs_le _ _ ⟨hxcube.1 i, hxcube.2 i⟩
        ⟨hxcube.1 j, hxcube.2 j⟩)).trans (jacobi_erase_sum_one_le n i)
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add_right hm _)) hs)

lemma jacobiTraceRegular_abs_le (n : ℕ) (a b : ℝ) (x : Fin n → ℝ)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    |jacobiTraceRegular n a b x| ≤
      (∑ i : Fin n, jacobiTraceWeight i) * (|a| + |a + b| + n) := by
  unfold jacobiTraceRegular
  calc
    _ ≤ ∑ i, |jacobiTraceWeight i * (a - (a + b) * x i +
        ∑ j ∈ Finset.univ.erase i, (1 - x i - x j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, jacobiTraceWeight i * (|a| + |a + b| + n) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (jacobiTraceWeight_nonneg i)]
      exact mul_le_mul_of_nonneg_left (jacobi_regular_row_abs_le n a b x hxcube i)
        (jacobiTraceWeight_nonneg i)
    _ = _ := (Finset.sum_mul _ _ _).symm

lemma jacobi_pair_ratio_plus_one_double_sum_le (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, (jacobiPositivePairRatio (x i) (x j) + 1)) ≤
      2 * jacobiPairTrace n x + (n : ℝ) ^ 2 := by
  simp_rw [Finset.sum_add_distrib]
  rw [jacobi_pair_ratio_double_sum]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ => jacobi_erase_sum_one_le n i
    _ = _ := by simp; ring

lemma jacobiItoDrift_sum_abs_le_pair_trace (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, |jacobiItoDrift n a b θ x i|) ≤
      2 * |θ| * ((n : ℝ) * (|a| + |a + b| + n) + 2 * jacobiPairTrace n x) := by
  calc
    _ ≤ ∑ i, 2 * |θ| * (|a| + |a + b| +
        ∑ j ∈ Finset.univ.erase i, (jacobiPositivePairRatio (x i) (x j) + 1)) :=
      Finset.sum_le_sum fun i _ => jacobiItoDrift_abs_le_pair_row n a b θ x hx hxcube i
    _ = 2 * |θ| * ((n : ℝ) * (|a| + |a + b|) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, (jacobiPositivePairRatio (x i) (x j) + 1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * |θ| * ((n : ℝ) * (|a| + |a + b|) +
        (2 * jacobiPairTrace n x + (n : ℝ) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (jacobi_pair_ratio_plus_one_double_sum_le n x) _) (by positivity)
    _ = _ := by ring

lemma jacobiItoDrift_sum_abs_le_weighted_trace (n : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, |jacobiItoDrift n a b θ x i|) ≤
      2 * (∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ x i) +
        2 * θ * ((n : ℝ) + 2 * ∑ i : Fin n, jacobiTraceWeight i) *
          (|a| + |a + b| + n) := by
  have hr := (abs_le.mp (jacobiTraceRegular_abs_le n a b x hxcube)).1
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4 * θ by positivity)
  calc
    _ ≤ 2 * θ * ((n : ℝ) * (|a| + |a + b| + n) + 2 * jacobiPairTrace n x) := by
      simpa only [abs_of_nonneg hθ] using jacobiItoDrift_sum_abs_le_pair_trace n a b θ x hx.injective hxcube
    _ ≤ 2 * θ * ((n : ℝ) * (|a| + |a + b| + n) + 2 * jacobiWeightedPairTrace n x) := by
      gcongr
      exact jacobiPairTrace_le_weighted n x hxcube
    _ = 2 * (∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ x i) +
        2 * θ * (n : ℝ) * (|a| + |a + b| + n) - 4 * θ * jacobiTraceRegular n a b x := by
      rw [jacobiItoDrift_weighted_sum n a b θ x hx]
      ring
    _ ≤ _ := by nlinarith only [hm]

lemma jacobiWeightedPairTrace_nonneg (n : ℕ) (x : Fin n → ℝ)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) : 0 ≤ jacobiWeightedPairTrace n x :=
  (jacobiPairTrace_nonneg n x hxcube).trans (jacobiPairTrace_le_weighted n x hxcube)

lemma jacobi_weighted_trace_cube_bounds (n : ℕ) (x : Fin n → ℝ)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    0 ≤ (∑ i, jacobiTraceWeight i * x i) ∧
      (∑ i, jacobiTraceWeight i * x i) ≤ ∑ i : Fin n, jacobiTraceWeight i := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (jacobiTraceWeight_nonneg i) (hxcube.1 i)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (jacobiTraceWeight_nonneg i) (hxcube.2 i)

lemma jacobi_positive_pair_trace_le_source_trace (n : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
    (x : Fin n → ℝ) (hx : StrictMono x) (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) :
    2 * θ * jacobiPairTrace n x ≤
      (∑ i, jacobiTraceWeight i * jacobiItoDrift n a b θ x i) +
        2 * θ * (∑ i : Fin n, jacobiTraceWeight i) * (|a| + |a + b| + n) := by
  have hpair := mul_le_mul_of_nonneg_left (jacobiPairTrace_le_weighted n x hxcube)
    (show 0 ≤ 2 * θ by positivity)
  have hreg := mul_le_mul_of_nonneg_left
    (abs_le.mp (jacobiTraceRegular_abs_le n a b x hxcube)).1
    (show 0 ≤ 2 * θ by positivity)
  rw [jacobiItoDrift_weighted_sum n a b θ x hx]
  nlinarith only [hpair, hreg]

end LaguerreGeneral.Internal
