module

public import OV.Tail
public import Mathlib.Analysis.PSeries

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

theorem quadraticFactor_entire : Differentiable ℂ quadraticFactor := by
  unfold quadraticFactor
  fun_prop

/-- A coarse bound for the finitely many large factors. -/
theorem norm_quadraticFactor_sub_one_le_large {w : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) :
    ‖quadraticFactor w - 1‖ ≤ (1 + B) * Real.exp (B + B ^ 2 / 2) + 1 := by
  have harg : ‖w + w ^ 2 / 2‖ ≤ B + B ^ 2 / 2 := by
    calc
      _ ≤ ‖w‖ + ‖w ^ 2 / 2‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w‖ ^ 2 / 2 := by norm_num [norm_div, norm_pow]
      _ ≤ B + B ^ 2 / 2 := by gcongr
  calc
    ‖quadraticFactor w - 1‖ ≤ ‖quadraticFactor w‖ + 1 := by simpa using norm_sub_le (quadraticFactor w) 1
    _ ≤ (1 + B) * Real.exp (B + B ^ 2 / 2) + 1 := by
      unfold quadraticFactor
      rw [norm_mul]
      gcongr
      · exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hw 1)
      · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr harg)

/-- Converting the ordered square bound to a summable cubic majorant. -/
theorem cube_le_rank_majorant {a K : ℝ} (hK : 0 ≤ K) (i : ℕ)
    (ha : ((i : ℝ) + 1) * a ^ 2 ≤ K) :
    |a| ^ 3 ≤ K ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hsq : a ^ 2 ≤ K / ((i : ℝ) + 1) := by
    rw [le_div_iff₀ hi]
    nlinarith [ha]
  have heq : (a ^ 2) ^ (3 / 2 : ℝ) = |a| ^ 3 := by
    rw [← sq_abs, ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    norm_num
  have hr := Real.rpow_le_rpow (sq_nonneg a) hsq (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [heq, Real.div_rpow hK hi.le] at hr
  exact hr

/-- On a fixed disk, the deviations of all genus-two factors in an ordered,
square-bounded family have a common summable bound. -/
theorem exists_quadraticFactor_majorant {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (i : ℕ) (a : ℝ) (z : ℂ),
      ((i : ℝ) + 1) * a ^ 2 ≤ K → ‖z‖ ≤ R →
      ‖quadraticFactor (z * (a : ℂ)) - 1‖ ≤ u i := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * R ^ 2 * K)
  let B := R * (K + 1)
  let C := (1 + B) * Real.exp (B + B ^ 2 / 2) + 1
  let D := 2 * R ^ 3 * K ^ (3 / 2 : ℝ)
  let u (i : ℕ) := if i < M then C else D / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hs : Summable (fun i : ℕ => D / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have hp := ((Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)).mul_left D
    have habs' (i : ℕ) : |(i : ℝ) + 1| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    simpa only [habs', mul_one_div] using hp
  refine ⟨u, hs.congr_cofinite ?_, ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop M] with i hi
    simp only [u, ite_eq_right (Nat.not_lt.mpr hi)]
  · intro i a z ha hz
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have ha2 : a ^ 2 ≤ K := by
      nlinarith [sq_nonneg a, Nat.cast_nonneg (α := ℝ) i]
    have habs : |a| ≤ K + 1 := by
      nlinarith [abs_nonneg a, sq_abs a, sq_nonneg K]
    dsimp only [u]
    split_ifs with hsmall
    · apply norm_quadraticFactor_sub_one_le_large (by positivity : 0 ≤ B)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hz habs (abs_nonneg a) hR
    · have hMi : M ≤ i := Nat.le_of_not_lt hsmall
      have hcast : (M : ℝ) ≤ i := by exact_mod_cast hMi
      have hw : ‖z * (a : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm : (i : ℝ) + 1 ≥ 4 * R ^ 2 * K := by linarith
        have hbound : (R * |a|) ^ 2 ≤ 1 / 4 := by
          have hprod := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * R ^ 2)
          have ht : ((i : ℝ) + 1) * (4 * R ^ 2 * a ^ 2) ≤ ((i : ℝ) + 1) * 1 := by nlinarith
          have hu := (mul_le_mul_iff_of_pos_left hi).mp ht
          nlinarith [sq_abs a]
        have hn : 0 ≤ R * |a| := mul_nonneg hR (abs_nonneg _)
        have : R * |a| ≤ 1 / 2 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hz (abs_nonneg a)).trans this
      calc
        _ ≤ 2 * ‖z * (a : ℂ)‖ ^ 3 := norm_quadraticFactor_sub_one_le hw
        _ = 2 * ‖z‖ ^ 3 * |a| ^ 3 := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; ring
        _ ≤ 2 * R ^ 3 * (K ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
          gcongr
          exact cube_le_rank_majorant hK i ha
        _ = _ := by dsimp [D]; ring

end OV
