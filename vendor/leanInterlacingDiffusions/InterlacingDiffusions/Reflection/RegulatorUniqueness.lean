module

public import InterlacingDiffusions.Reflection.Stopped
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-! Classical uniqueness of the individual regulators for strictly separated
continuous walls. Existence and stochastic uniqueness are not asserted. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Actual Stieltjes contact support forces local constancy at a noncontact point. -/
theorem stieltjes_locally_constant_of_noncontact (k : StieltjesFunction ℝ≥0)
    (hk : Continuous k) (f g : C(ℝ≥0, ℝ))
    (hnull : k.measure {s | f s < g s} = 0) {t : ℝ≥0} (ht : f t < g t) :
    ∀ᶠ s in 𝓝 t, k s = k t := by
  obtain ⟨a, b, htI, hI, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isOpen_lt f.continuous g.continuous).mem_nhds ht)
  have hzero : k.measure (Icc a b) = 0 := measure_mono_null hsub hnull
  rw [k.measure_Icc, hk.continuousAt.continuousWithinAt.leftLim_eq,
    ENNReal.ofReal_eq_zero] at hzero
  filter_upwards [hI] with s hs
  have has := k.mono hs.1
  have hsb := k.mono hs.2
  have hat := k.mono htI.1
  have htb := k.mono htI.2
  linarith

/-- For strictly separated walls, both increasing regulators are individually unique. -/
theorem TwoWallSolution.regulators_unique {z l r : C(ℝ≥0, ℝ)}
    (S T : TwoWallSolution z l r) (hsep : ∀ t, l t < r t) :
    S.lowerPush = T.lowerPush ∧ S.upperPush = T.upperPush := by
  have hpath (t : ℝ≥0) : S.path t = T.path t :=
    congrArg (fun f : C(ℝ≥0, ℝ) => f t) (S.path_unique T)
  have hnet (t : ℝ≥0) : S.lowerPush t - T.lowerPush t = S.upperPush t - T.upperPush t := by
    have h := S.net_unique T t
    linarith
  have hc : IsLocallyConstant (fun t => S.lowerPush t - T.lowerPush t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_cases hl : l t < S.path t
    · have hS := stieltjes_locally_constant_of_noncontact S.lowerPush S.continuous_lower
        l S.path S.lower_contact hl
      have hT := stieltjes_locally_constant_of_noncontact T.lowerPush T.continuous_lower
        l T.path T.lower_contact (by rw [← hpath t]; exact hl)
      filter_upwards [hS, hT] with s hs ht
      rw [hs, ht]
    · have hu : S.path t < r t := lt_of_le_of_lt (le_of_not_gt hl) (hsep t)
      have hS := stieltjes_locally_constant_of_noncontact S.upperPush S.continuous_upper
        S.path r S.upper_contact hu
      have hT := stieltjes_locally_constant_of_noncontact T.upperPush T.continuous_upper
        T.path r T.upper_contact (by rw [← hpath t]; exact hu)
      filter_upwards [hS, hT] with s hs ht
      rw [hnet s, hnet t, hs, ht]
  have hL (t : ℝ≥0) : S.lowerPush t = T.lowerPush t := by
    have h := hc.apply_eq_of_preconnectedSpace t 0
    rw [S.lower_zero, T.lower_zero] at h
    linarith
  constructor
  · exact StieltjesFunction.ext hL
  · apply StieltjesFunction.ext
    intro t
    have h := hnet t
    rw [hL t] at h
    linarith

/-- Individual regulator uniqueness on a strictly separated stopped prefix. -/
theorem TwoWallSolution.regulators_eq_on_prefix {z l r : C(ℝ≥0, ℝ)}
    (S R : TwoWallSolution z l r) (T : ℝ≥0)
    (hsep : ∀ t, t ≤ T → l t < r t) :
    ∀ t, t ≤ T → S.lowerPush t = R.lowerPush t ∧ S.upperPush t = R.upperPush t := by
  have h := (S.stopped T).regulators_unique (R.stopped T)
    (fun t => hsep (min t T) (min_le_right _ _))
  intro t ht
  constructor
  · have heq := congrArg (fun k : StieltjesFunction ℝ≥0 => k t) h.1
    simpa [TwoWallSolution.stopped, min_eq_left ht] using heq
  · have heq := congrArg (fun k : StieltjesFunction ℝ≥0 => k t) h.2
    simpa [TwoWallSolution.stopped, min_eq_left ht] using heq

end InterlacingDiffusions.Reflection
