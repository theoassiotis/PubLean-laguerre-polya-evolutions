module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Topology.Algebra.Order.Field

/-! Gamma ratios for the normalization of Laguerre wavefunctions. -/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset

namespace InverseWishart

private theorem gamma_add_nat_eq_prod (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + (n : ℝ)) =
      Real.Gamma a * ∏ j ∈ range n, (a + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0),
      ih, Finset.prod_range_succ]
    ring

/-- The exact gamma ratio used after the Laguerre coefficient estimate in Lemma 5.3. -/
theorem tendsto_gammaFactorialRatio (ν : ℝ) (hν : -1 < ν) :
    Tendsto (fun n : ℕ => Real.Gamma ((n : ℝ) + ν + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ ν))
      atTop (𝓝 1) := by
  let a := ν + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hGa := Real.Gamma_pos_of_pos ha
  have hG : Tendsto (fun n => Real.Gamma a / Real.GammaSeq a n) atTop (𝓝 1) := by
    convert tendsto_const_nhds.div (Real.GammaSeq_tendsto_Gamma a) hGa.ne' using 1
    exact congrArg nhds (div_self hGa.ne').symm
  have hR : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + a)) atTop (𝓝 1) := by
    have hz : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat a
    have hh := (tendsto_const_nhds.add hz : Tendsto (fun n : ℕ => 1 + a / (n : ℝ)) atTop
      (𝓝 (1 + (0 : ℝ)))).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simp only [add_zero, inv_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp [hn'.ne', (add_pos hn' ha).ne']
  have ht := hG.mul hR
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg := Real.Gamma_pos_of_pos (add_pos ha hn')
  have hnfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have haN : 0 < (n : ℝ) + a := add_pos hn' ha
  have hGden : (∏ j ∈ range (n + 1), (a + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hP : (∏ j ∈ range (n + 1), (a + (j : ℝ))) =
      (Real.Gamma (a + (n : ℝ)) * (a + (n : ℝ))) / Real.Gamma a := by
    rw [prod_range_succ, gamma_add_nat_eq_prod a ha n]
    field_simp [hGa.ne']
  have hnp : 0 < (n : ℝ) ^ ν := Real.rpow_pos_of_pos hn' _
  have hnpa : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn' _
  have hpa : (n : ℝ) ^ a = (n : ℝ) ^ ν * (n : ℝ) := by
    rw [show a = ν + 1 from rfl, Real.rpow_add hn', Real.rpow_one]
  have harg : a + (n : ℝ) = (n : ℝ) + ν + 1 := by dsimp [a]; ring
  change Real.Gamma a / Real.GammaSeq a n * ((n : ℝ) / ((n : ℝ) + a)) = _
  rw [Real.GammaSeq, hP, hpa, ← harg]
  field_simp [hn'.ne', hGa.ne', hg.ne', hnfac, hnp.ne', haN.ne', (add_pos ha hn').ne']
  ring

/-- A positive bound uniform in the degree (nge 1). -/
theorem gammaFactorialRatio_bounded (ν : ℝ) (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Real.Gamma ((n : ℝ) + ν + 1) ≤ C * ((n.factorial : ℝ) * (n : ℝ) ^ ν) := by
  let R : ℕ → ℝ := fun n =>
    Real.Gamma ((n : ℝ) + ν + 1) / ((n.factorial : ℝ) * (n : ℝ) ^ ν)
  have ht : Tendsto R atTop (𝓝 1) := tendsto_gammaFactorialRatio ν hν
  have hev := (tendsto_order.mp ht).2 2 (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp hev
  let C := 2 + ∑ j ∈ range m, |R j|
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n.factorial : ℝ) * (n : ℝ) ^ ν :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) (Real.rpow_pos_of_pos hn' _)
  apply (div_le_iff₀ hden).mp
  change R n ≤ C
  by_cases hnm : m ≤ n
  · exact ((hm n hnm).trans_le (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))).le
  · have h := single_le_sum (fun j _ => abs_nonneg (R j)) (mem_range.mpr (lt_of_not_ge hnm))
    exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left (by norm_num)))

end InverseWishart
