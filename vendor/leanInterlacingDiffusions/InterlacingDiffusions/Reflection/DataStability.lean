module

public import InterlacingDiffusions.Reflection.TwoWallUniqueness
import Mathlib.Tactic

/-! Prefix stability for actual two-wall solutions when the input and both
continuous walls vary.  These are estimates for supplied classical solutions;
no existence or stochastic identification is asserted. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Reflection

private theorem net_sub_le_of_data_bounds {z z' l l' r r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l' r')
    {εz εl εr : ℝ} (hεz : 0 ≤ εz) (hεl : 0 ≤ εl) (hεr : 0 ≤ εr)
    (t : ℝ≥0)
    (hinput : ∀ u, u ≤ t → |z u - z' u| ≤ εz)
    (hlower : ∀ u, u ≤ t → |l u - l' u| ≤ εl)
    (hupper : ∀ u, u ≤ t → |r u - r' u| ≤ εr) :
    S.net t - T.net t ≤ εz + max εl εr := by
  by_contra h
  have hpos : εz + max εl εr < S.net t - T.net t := lt_of_not_ge h
  have hc : Continuous (fun u => S.net u - T.net u) :=
    (S.continuous_lower.sub S.continuous_upper).sub
      (T.continuous_lower.sub T.continuous_upper)
  let A : Set ℝ≥0 := Icc 0 t ∩ {u | S.net u - T.net u ≤ εz + max εl εr}
  have hcompact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hwall : 0 ≤ max εl εr := by
    simpa using max_le_max hεl hεr
  have hthreshold : 0 ≤ εz + max εl εr := add_nonneg hεz hwall
  have hnonempty : A.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le⟩, by
    simpa [TwoWallSolution.net, S.lower_zero, S.upper_zero,
      T.lower_zero, T.upper_zero] using hthreshold⟩⟩
  obtain ⟨a, ha, hgreatest⟩ := hcompact.exists_isGreatest hnonempty
  have hat : a ≤ t := ha.1.2
  have hgap : ∀ u ∈ Ioc a t, T.path u + max εl εr < S.path u := by
    intro u hu
    have hnet : εz + max εl εr < S.net u - T.net u := by
      by_contra hlt
      have huA : u ∈ A := ⟨⟨zero_le, hu.2⟩, le_of_not_gt hlt⟩
      exact (not_le_of_gt hu.1) (hgreatest huA)
    have hi := (abs_le.mp (hinput u hu.2)).1
    rw [S.decomposition, T.decomposition]
    dsimp [TwoWallSolution.net] at hnet
    linarith
  have hL : S.lowerPush a = S.lowerPush t := by
    apply stieltjes_eq_of_measure_Ioc_zero _ hat
    apply measure_mono_null (t := {u | l u < S.path u}) _ S.lower_contact
    intro u hu
    change l u < S.path u
    have hg := hgap u hu
    have hb := T.lower_bound u
    have hl := (abs_le.mp (hlower u hu.2)).2
    have hm := le_max_left εl εr
    linarith
  have hU : T.upperPush a = T.upperPush t := by
    apply stieltjes_eq_of_measure_Ioc_zero _ hat
    apply measure_mono_null (t := {u | T.path u < r' u}) _ T.upper_contact
    intro u hu
    change T.path u < r' u
    have hg := hgap u hu
    have hb := S.upper_bound u
    have hr := (abs_le.mp (hupper u hu.2)).2
    have hm := le_max_right εl εr
    linarith
  have hLm := T.lowerPush.mono hat
  have hUm := S.upperPush.mono hat
  have hstart : S.net a - T.net a ≤ εz + max εl εr := ha.2
  dsimp [TwoWallSolution.net] at hstart hpos
  linarith

/-- Prefix stability of the signed correction under input and wall perturbations.
Both actual supplied regulator pairs satisfy their own contact conditions. -/
theorem TwoWallSolution.net_data_stability {z z' l l' r r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l' r')
    {εz εl εr : ℝ} (hεz : 0 ≤ εz) (hεl : 0 ≤ εl) (hεr : 0 ≤ εr)
    (t : ℝ≥0)
    (hinput : ∀ u, u ≤ t → |z u - z' u| ≤ εz)
    (hlower : ∀ u, u ≤ t → |l u - l' u| ≤ εl)
    (hupper : ∀ u, u ≤ t → |r u - r' u| ≤ εr) :
    |S.net t - T.net t| ≤ εz + max εl εr := by
  apply abs_le.mpr
  constructor
  · have h := net_sub_le_of_data_bounds T S hεz hεl hεr t
      (fun u hu => by simpa only [abs_sub_comm] using hinput u hu)
      (fun u hu => by simpa only [abs_sub_comm] using hlower u hu)
      (fun u hu => by simpa only [abs_sub_comm] using hupper u hu)
    linarith
  · exact net_sub_le_of_data_bounds S T hεz hεl hεr t hinput hlower hupper

/-- Prefix stability of the reflected path under perturbation of all three data.
The estimate does not require strict separation of the supplied walls. -/
theorem TwoWallSolution.path_data_stability {z z' l l' r r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l' r')
    {εz εl εr : ℝ} (hεz : 0 ≤ εz) (hεl : 0 ≤ εl) (hεr : 0 ≤ εr)
    (t : ℝ≥0)
    (hinput : ∀ u, u ≤ t → |z u - z' u| ≤ εz)
    (hlower : ∀ u, u ≤ t → |l u - l' u| ≤ εl)
    (hupper : ∀ u, u ≤ t → |r u - r' u| ≤ εr) :
    |S.path t - T.path t| ≤ 2 * εz + max εl εr := by
  have hn := S.net_data_stability T hεz hεl hεr t hinput hlower hupper
  have hi := hinput t le_rfl
  have heq : S.path t - T.path t = (z t - z' t) + (S.net t - T.net t) := by
    rw [S.decomposition, T.decomposition]
    dsimp [TwoWallSolution.net]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

end InterlacingDiffusions.Reflection
