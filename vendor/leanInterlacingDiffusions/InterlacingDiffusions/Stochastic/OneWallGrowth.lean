module

public import InterlacingDiffusions.Reflection.OneWall
public import InterlacingDiffusions.Reflection.DataStability
import Mathlib.Tactic

/-! Prefix estimates independent of an artificial upper wall. The reference is
literal one-lower-wall reflection of a constant input. These are deterministic
tools for outer-row localization, not an SDER existence theorem. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Reflection of a constant stays between that constant and the prefix wall cap. -/
theorem lowerPath_const_abs_le (c : ℝ) (l : C(ℝ≥0, ℝ)) (T : ℝ≥0)
    {A : ℝ} (hc : |c| ≤ A) (hl : ∀ s ≤ T, |l s| ≤ A) :
    |lowerPath (ContinuousMap.const ℝ≥0 c) l T| ≤ A := by
  have hA : 0 ≤ A := (abs_nonneg c).trans hc
  have hreg : lowerRegulator (ContinuousMap.const ℝ≥0 c) l T ≤ A - c := by
    apply csSup_le ((nonempty_Icc.mpr (show 0 ≤ T from zero_le)).image _)
    rintro a ⟨s, hs, rfl⟩
    apply max_le
    · linarith [(abs_le.mp hc).2]
    · change l s - c ≤ A - c
      linarith [(abs_le.mp (hl s hs.2)).2]
  apply abs_le.mpr
  have hnon := lowerRegulator_nonneg (ContinuousMap.const ℝ≥0 c) l T
  change -A ≤ c + lowerRegulator (ContinuousMap.const ℝ≥0 c) l T ∧
    c + lowerRegulator (ContinuousMap.const ℝ≥0 c) l T ≤ A
  exact ⟨by linarith [(abs_le.mp hc).1], by linarith⟩

/-- Literal lower reflection with a zero upper regulator. The harmless upper
wall is enlarged outside any prefix on which the reflected path is below it. -/
def lowerReferenceSolution (z l r : C(ℝ≥0, ℝ)) (h0 : l 0 ≤ z 0) :
    TwoWallSolution z l (⟨fun t => max (r t) (lowerPath z l t), r.continuous.max (continuous_lowerPath z l)⟩) where
  path := ⟨lowerPath z l, continuous_lowerPath z l⟩
  lowerPush := lowerRegulatorStieltjes z l
  upperPush := 0
  continuous_lower := continuous_lowerRegulator z l
  continuous_upper := continuous_const
  lower_zero := lowerRegulator_zero z l h0
  upper_zero := rfl
  decomposition := fun _ => by simp [lowerPath, lowerRegulatorStieltjes]
  lower_bound := le_lowerPath z l
  upper_bound := fun _ => le_max_right _ _
  lower_contact := lowerRegulatorMeasure_noncontact z l
  upper_contact := by simp

/-- Uniform in the artificial constant upper wall R. The lower wall and initial
state only need a cap on the chosen prefix. -/
theorem TwoWallSolution.abs_le_const_reference {z l : C(ℝ≥0, ℝ)} (R c : ℝ)
    (S : TwoWallSolution z l (ContinuousMap.const ℝ≥0 R)) (T : ℝ≥0)
    {A ε : ℝ} (h0 : l 0 ≤ c) (hc : |c| ≤ A)
    (hl : ∀ s ≤ T, |l s| ≤ A) (hAR : A ≤ R) (hε : 0 ≤ ε)
    (hz : ∀ s ≤ T, |z s - c| ≤ ε) :
    ∀ t ≤ T, |S.path t| ≤ A + 2 * ε := by
  let E := lowerReferenceSolution (ContinuousMap.const ℝ≥0 c) l
    (ContinuousMap.const ℝ≥0 R) h0
  intro t ht
  have hbound (s : ℝ≥0) (hs : s ≤ T) :
      |E.path s| ≤ A := lowerPath_const_abs_le c l s hc (fun u hu => hl u (hu.trans hs))
  have hpath := S.path_data_stability E hε (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) t
    (fun s hs => hz s (hs.trans ht)) (fun _ _ => by simp)
    (fun s hs => by
      have hle : lowerPath (ContinuousMap.const ℝ≥0 c) l s ≤ R :=
        ((le_abs_self _).trans (hbound s (hs.trans ht))).trans hAR
      simp [max_eq_left hle])
  have htri := abs_add_le (S.path t - E.path t) (E.path t)
  have hid : S.path t - E.path t + E.path t = S.path t := by ring
  rw [hid] at htri
  simp only [max_self, add_zero] at hpath
  linarith [hbound t ht]

end InterlacingDiffusions.Reflection
