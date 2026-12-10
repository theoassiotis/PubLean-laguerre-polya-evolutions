module

public import LaguerreEvolution.Internal.ItoL2Process
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A produced fast finite approximation, with summable-radius adjacent errors. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def itoApproxRadius (n : ℕ) : ℝ≥0 := (1 / 2) ^ n

lemma itoApproxRadius_pos (n : ℕ) : 0 < itoApproxRadius n := by
  exact pow_pos (by norm_num : (0 : ℝ≥0) < 1 / 2) n

lemma itoApproxRadius_real (n : ℕ) : (itoApproxRadius n : ℝ) = (1 / 2 : ℝ) ^ n := by
  simp only [itoApproxRadius, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

lemma itoApproxRadius_succ_le (n : ℕ) : itoApproxRadius (n + 1) ≤ itoApproxRadius n := by
  unfold itoApproxRadius
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

lemma itoApproxRadius_summable : Summable (fun n => (itoApproxRadius n : ℝ)) := by
  simp only [itoApproxRadius_real]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma itoApproxRadius_tendsto : Tendsto (fun n => (itoApproxRadius n : ℝ)) atTop (nhds 0) := by
  simp only [itoApproxRadius_real]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma exists_fast_ito_approximation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : predictableL2Closure ℱ P) :
    ∃ x : ℕ → PredictableInterval ℱ P →₀ ℝ,
      Tendsto (fun n => intervalInputInClosure ℱ P (x n)) atTop (nhds H) ∧
        ∀ n, ‖intervalInputInClosure ℱ P (x (n + 1) - x n)‖ ≤ (itoApproxRadius n : ℝ) ^ 2 := by
  have hx (n) : ∃ x : PredictableInterval ℱ P →₀ ℝ,
      ‖intervalInputInClosure ℱ P x - H‖ < (itoApproxRadius n : ℝ) ^ 2 / 4 := by
    obtain ⟨x, hx⟩ := (intervalInputInClosure_denseRange ℱ P).exists_dist_lt H
      (div_pos (pow_pos (show 0 < (itoApproxRadius n : ℝ) from itoApproxRadius_pos n) 2)
        (by norm_num : (0 : ℝ) < 4))
    rw [dist_eq_norm, norm_sub_rev] at hx
    exact ⟨x, hx⟩
  choose x hx using hx
  refine ⟨x, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hlim : Tendsto (fun n => (itoApproxRadius n : ℝ) ^ 2 / 4) atTop (nhds 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_div] using
        (itoApproxRadius_tendsto.pow 2).div_const 4
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hx n).le) hlim
  · intro n
    have hnext : (itoApproxRadius (n + 1) : ℝ) ^ 2 ≤ (itoApproxRadius n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (itoApproxRadius_succ_le n) 2
    calc
      _ = ‖(intervalInputInClosure ℱ P (x (n + 1)) - H) -
          (intervalInputInClosure ℱ P (x n) - H)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖intervalInputInClosure ℱ P (x (n + 1)) - H‖ +
          ‖intervalInputInClosure ℱ P (x n) - H‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [hx (n + 1), hx n, hnext, sq_nonneg (itoApproxRadius n : ℝ)]

end LaguerreGeneral.Internal
