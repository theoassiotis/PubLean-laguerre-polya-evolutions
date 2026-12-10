module

public import InterlacingDiffusions.Reflection.OneWall
public import InterlacingDiffusions.Reflection.Stopped

/-! A genuine local construction for separated moving walls, using one active wall.
The small-oscillation hypotheses are explicit. Global concatenation is a separate
obligation; no assertion at a collapsing-barrier endpoint is made. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

theorem lowerPath_le_upper_of_small_oscillation (z l r : C(ℝ≥0, ℝ))
    {δ : ℝ} (_hδ : 0 ≤ δ) (hwidth : 4 * δ ≤ r 0 - l 0)
    (hmid : 2 * z 0 ≤ l 0 + r 0)
    (hz : ∀ t, |z t - z 0| ≤ δ) (hl : ∀ t, |l t - l 0| ≤ δ)
    (hr : ∀ t, |r t - r 0| ≤ δ) : ∀ t, lowerPath z l t ≤ r t := by
  let C : ℝ := max 0 (l 0 - z 0 + 2 * δ)
  have hC : 0 ≤ C := le_max_left _ _
  have hwall : ∀ t, l t ≤ z t + C := by
    intro t
    have hzt := abs_le.mp (hz t)
    have hlt := abs_le.mp (hl t)
    have hc : l 0 - z 0 + 2 * δ ≤ C := le_max_right _ _
    linarith
  have hreg (t : ℝ≥0) : lowerRegulator z l t ≤ C :=
    lowerRegulator_le z l (fun _ => C) (fun _ _ _ => le_rfl) hC hwall t
  intro t
  have hzt := abs_le.mp (hz t)
  have hrt := abs_le.mp (hr t)
  have hk := hreg t
  unfold lowerPath
  by_cases hc : 0 ≤ l 0 - z 0 + 2 * δ
  · change lowerRegulator z l t ≤ max 0 (l 0 - z 0 + 2 * δ) at hk
    rw [max_eq_right hc] at hk
    linarith
  · change lowerRegulator z l t ≤ max 0 (l 0 - z 0 + 2 * δ) at hk
    rw [max_eq_left (le_of_not_ge hc)] at hk
    linarith

/-- If all three paths have small global oscillation relative to the initial
wall width, one of the explicit one-wall maps is an actual two-wall solution. -/
theorem exists_twoWallSolution_of_small_oscillation (z l r : C(ℝ≥0, ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ) (hwidth : 4 * δ ≤ r 0 - l 0)
    (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0)
    (hz : ∀ t, |z t - z 0| ≤ δ) (hl : ∀ t, |l t - l 0| ≤ δ)
    (hr : ∀ t, |r t - r 0| ≤ δ) : Nonempty (TwoWallSolution z l r) := by
  by_cases hmid : 2 * z 0 ≤ l 0 + r 0
  · exact ⟨{
      path := ⟨lowerPath z l, continuous_lowerPath z l⟩
      lowerPush := lowerRegulatorStieltjes z l
      upperPush := StieltjesFunction.const ℝ≥0 0
      continuous_lower := continuous_lowerRegulator z l
      continuous_upper := continuous_const
      lower_zero := lowerRegulator_zero z l hinitL
      upper_zero := rfl
      decomposition := by intro t; simp [lowerPath, lowerRegulatorStieltjes]
      lower_bound := le_lowerPath z l
      upper_bound := lowerPath_le_upper_of_small_oscillation z l r hδ hwidth hmid hz hl hr
      lower_contact := lowerRegulatorMeasure_noncontact z l
      upper_contact := by simp [StieltjesFunction.measure_const] }⟩
  · have hz' : ∀ t, |(-z) t - (-z) 0| ≤ δ := by
      intro t
      simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hz t
    have hl' : ∀ t, |(-r) t - (-r) 0| ≤ δ := by
      intro t
      simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hr t
    have hr' : ∀ t, |(-l) t - (-l) 0| ≤ δ := by
      intro t
      simpa only [ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm] using hl t
    have hbound := lowerPath_le_upper_of_small_oscillation (-z) (-r) (-l) hδ
      (by simp only [ContinuousMap.neg_apply]; linarith)
      (by simp only [ContinuousMap.neg_apply]; linarith) hz' hl' hr'
    have hL (t : ℝ≥0) : l t ≤ upperPath z r t := by
      rw [upperPath_eq_neg_lowerPath]
      have h := neg_le_neg (hbound t)
      simpa using h
    exact ⟨{
      path := ⟨upperPath z r, continuous_upperPath z r⟩
      lowerPush := StieltjesFunction.const ℝ≥0 0
      upperPush := lowerRegulatorStieltjes (-z) (-r)
      continuous_lower := continuous_const
      continuous_upper := continuous_upperRegulator z r
      lower_zero := rfl
      upper_zero := upperRegulator_zero z r hinitU
      decomposition := by intro t; simp [upperPath, upperCorrection, upperRegulator,
        lowerRegulatorStieltjes, sub_eq_add_neg]
      lower_bound := hL
      upper_bound := upperPath_le z r
      lower_contact := by simp [StieltjesFunction.measure_const]
      upper_contact := upperRegulatorMeasure_noncontact z r }⟩

/-- An actual solution on a fixed stopped prefix under explicit oscillation control. -/
theorem exists_stopped_twoWallSolution_of_small_oscillation (z l r : C(ℝ≥0, ℝ))
    (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (hwidth : 4 * δ ≤ r 0 - l 0)
    (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0)
    (hz : ∀ t, t ≤ T → |z t - z 0| ≤ δ)
    (hl : ∀ t, t ≤ T → |l t - l 0| ≤ δ)
    (hr : ∀ t, t ≤ T → |r t - r 0| ≤ δ) :
    Nonempty (TwoWallSolution (stoppedContinuous z T)
      (stoppedContinuous l T) (stoppedContinuous r T)) := by
  apply exists_twoWallSolution_of_small_oscillation
    (stoppedContinuous z T) (stoppedContinuous l T) (stoppedContinuous r T) hδ
  · simpa using hwidth
  · simpa using hinitL
  · simpa using hinitU
  · intro t
    simpa using hz (min t T) (min_le_right _ _)
  · intro t
    simpa using hl (min t T) (min_le_right _ _)
  · intro t
    simpa using hr (min t T) (min_le_right _ _)

/-- Continuous input and initially separated continuous walls admit an actual
solution on some positive stopped prefix, including initial wall-contact starts. -/
theorem exists_stopped_twoWallSolution_local_separated (z l r : C(ℝ≥0, ℝ))
    (hsep : l 0 < r 0) (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0) :
    ∃ T : ℝ≥0, 0 < T ∧ (∀ t, t ≤ T → l t < r t) ∧
      Nonempty (TwoWallSolution (stoppedContinuous z T)
        (stoppedContinuous l T) (stoppedContinuous r T)) := by
  let δ : ℝ := (r 0 - l 0) / 8
  have hδ : 0 < δ := div_pos (sub_pos.mpr hsep) (by norm_num)
  have hwidth : 4 * δ ≤ r 0 - l 0 := by dsimp [δ]; linarith
  have hznb : {t | |z t - z 0| < δ} ∈ 𝓝 (0 : ℝ≥0) :=
    (isOpen_lt (z.continuous.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hδ)
  have hlnb : {t | |l t - l 0| < δ} ∈ 𝓝 (0 : ℝ≥0) :=
    (isOpen_lt (l.continuous.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hδ)
  have hrnb : {t | |r t - r 0| < δ} ∈ 𝓝 (0 : ℝ≥0) :=
    (isOpen_lt (r.continuous.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hδ)
  have hnb : {t | |z t - z 0| < δ ∧ |l t - l 0| < δ ∧ |r t - r 0| < δ} ∈
      𝓝 (0 : ℝ≥0) := Filter.inter_mem hznb (Filter.inter_mem hlnb hrnb)
  obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds hnb
    (show ∃ u : ℝ≥0, 0 < u from ⟨1, by norm_num⟩)
  have hhalf : b / 2 < b := div_lt_self hb (by norm_num)
  refine ⟨b / 2, div_pos hb (by norm_num), ?_, ?_⟩
  · intro t ht
    have hlt := (hsub ⟨zero_le, ht.trans_lt hhalf⟩).2.1
    have hrt := (hsub ⟨zero_le, ht.trans_lt hhalf⟩).2.2
    have hla := abs_le.mp hlt.le
    have hra := abs_le.mp hrt.le
    dsimp [δ] at hla hra
    linarith
  apply exists_stopped_twoWallSolution_of_small_oscillation z l r (b / 2)
    hδ.le hwidth hinitL hinitU
  · intro t ht
    exact (hsub ⟨zero_le, ht.trans_lt hhalf⟩).1.le
  · intro t ht
    exact (hsub ⟨zero_le, ht.trans_lt hhalf⟩).2.1.le
  · intro t ht
    exact (hsub ⟨zero_le, ht.trans_lt hhalf⟩).2.2.le

theorem exists_stopped_twoWallSolution_local (z l r : C(ℝ≥0, ℝ))
    (hsep : l 0 < r 0) (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0) :
    ∃ T : ℝ≥0, 0 < T ∧ Nonempty (TwoWallSolution (stoppedContinuous z T)
      (stoppedContinuous l T) (stoppedContinuous r T)) := by
  obtain ⟨T, hT, _, hsol⟩ := exists_stopped_twoWallSolution_local_separated z l r
    hsep hinitL hinitU
  exact ⟨T, hT, hsol⟩

end InterlacingDiffusions.Reflection
