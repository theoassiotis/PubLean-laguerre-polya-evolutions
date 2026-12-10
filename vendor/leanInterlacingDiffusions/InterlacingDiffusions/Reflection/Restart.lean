module

public import InterlacingDiffusions.Reflection.RegulatorUniqueness
public import Mathlib.MeasureTheory.Measure.Comap

/-! Deterministic time restart of actual continuous Stieltjes regulators and
two-wall solutions. This is a pathwise construction, with no stochastic claim. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Restart a continuous increasing regulator, subtracting its current value. -/
def restartStieltjes (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (a : ℝ≥0) :
    StieltjesFunction ℝ≥0 where
  toFun t := k (a + t) - k a
  mono' s t h := sub_le_sub_right (k.mono (show a + s ≤ a + t from by gcongr)) _
  right_continuous' t :=
    ((hk.comp (continuous_const.add continuous_id)).sub continuous_const).continuousAt.continuousWithinAt

@[simp] theorem restartStieltjes_apply (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (a t : ℝ≥0) : restartStieltjes k hk a t = k (a + t) - k a := rfl

theorem continuous_restartStieltjes (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (a : ℝ≥0) : Continuous (restartStieltjes k hk a) :=
  (hk.comp (continuous_const.add continuous_id)).sub continuous_const

theorem add_nnreal_image (a : ℝ≥0) (E : Set ℝ≥0) :
    (fun t : ℝ≥0 => a + t) '' E = (fun t : ℝ≥0 => t - a) ⁻¹' E ∩ Ici a := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by simpa using hs, le_add_of_nonneg_right (show 0 ≤ s from zero_le)⟩
  · rintro ⟨ht, ha⟩
    exact ⟨t - a, ht, add_tsub_cancel_of_le ha⟩

theorem measurableSet_add_nnreal_image (a : ℝ≥0) {E : Set ℝ≥0} (hE : MeasurableSet E) :
    MeasurableSet ((fun t : ℝ≥0 => a + t) '' E) := by
  rw [add_nnreal_image]
  exact (hE.preimage (by fun_prop)).inter measurableSet_Ici

/-- The actual tail regulator measure is the pullback under time translation. -/
theorem restartStieltjes_measure (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (a : ℝ≥0) : (restartStieltjes k hk a).measure =
      k.measure.comap (fun t : ℝ≥0 => a + t) := by
  apply Measure.ext_of_Icc
  intro s t hst
  rw [Measure.comap_apply _ (fun _ _ h => add_left_cancel h)
    (fun _ h => measurableSet_add_nnreal_image a h) _ measurableSet_Icc]
  have hset : (fun u : ℝ≥0 => a + u) '' Icc s t = Icc (a + s) (a + t) := by
    rw [add_nnreal_image]
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨hs, ht⟩, ha⟩
      constructor
      · have h : a + s ≤ a + (u - a) := by gcongr
        exact h.trans_eq (add_tsub_cancel_of_le ha)
      · have h : a + (u - a) ≤ a + t := by gcongr
        exact (add_tsub_cancel_of_le ha).symm.trans_le h
    · rintro ⟨hs, ht⟩
      have ha : a ≤ u := (le_add_of_nonneg_right (show 0 ≤ s from zero_le)).trans hs
      constructor
      · constructor
        · have h : a + s ≤ a + (u - a) := hs.trans_eq (add_tsub_cancel_of_le ha).symm
          exact (add_le_add_iff_left a).mp h
        · have h : a + (u - a) ≤ a + t := (add_tsub_cancel_of_le ha).trans_le ht
          exact (add_le_add_iff_left a).mp h
      · exact ha
  rw [hset, StieltjesFunction.measure_Icc, StieltjesFunction.measure_Icc,
    (continuous_restartStieltjes k hk a).continuousAt.continuousWithinAt.leftLim_eq,
    hk.continuousAt.continuousWithinAt.leftLim_eq]
  congr 1
  simp only [restartStieltjes_apply]
  ring

def restartContinuous (f : C(ℝ≥0, ℝ)) (a : ℝ≥0) : C(ℝ≥0, ℝ) where
  toFun t := f (a + t)
  continuous_toFun := f.continuous.comp (continuous_const.add continuous_id)

@[simp] theorem restartContinuous_apply (f : C(ℝ≥0, ℝ)) (a t : ℝ≥0) :
    restartContinuous f a t = f (a + t) := rfl

def restartInput (z : C(ℝ≥0, ℝ)) (x : ℝ) (a : ℝ≥0) : C(ℝ≥0, ℝ) where
  toFun t := z (a + t) - z a + x
  continuous_toFun := ((z.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const).add continuous_const

@[simp] theorem restartInput_apply (z : C(ℝ≥0, ℝ)) (x : ℝ) (a t : ℝ≥0) :
    restartInput z x a t = z (a + t) - z a + x := rfl

theorem restart_contact_null (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (f g : C(ℝ≥0, ℝ)) (a : ℝ≥0) (hnull : k.measure {t | f t < g t} = 0) :
    (restartStieltjes k hk a).measure
      {t | restartContinuous f a t < restartContinuous g a t} = 0 := by
  rw [restartStieltjes_measure, Measure.comap_apply _ (fun _ _ h => add_left_cancel h)
    (fun _ h => measurableSet_add_nnreal_image a h) _
    (isOpen_lt (restartContinuous f a).continuous (restartContinuous g a).continuous).measurableSet]
  apply measure_mono_null _ hnull
  rintro _ ⟨s, hs, rfl⟩
  exact hs

/-- Restart the full reflected solution using the current reflected location. -/
def TwoWallSolution.restart {z l r : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l r) (a : ℝ≥0) :
    TwoWallSolution (restartInput z (S.path a) a)
      (restartContinuous l a) (restartContinuous r a) where
  path := restartContinuous S.path a
  lowerPush := restartStieltjes S.lowerPush S.continuous_lower a
  upperPush := restartStieltjes S.upperPush S.continuous_upper a
  continuous_lower := continuous_restartStieltjes _ S.continuous_lower a
  continuous_upper := continuous_restartStieltjes _ S.continuous_upper a
  lower_zero := by simp
  upper_zero := by simp
  decomposition t := by
    change S.path (a + t) = z (a + t) - z a + S.path a +
      (S.lowerPush (a + t) - S.lowerPush a) - (S.upperPush (a + t) - S.upperPush a)
    rw [S.decomposition (a + t), S.decomposition a]
    ring
  lower_bound t := S.lower_bound (a + t)
  upper_bound t := S.upper_bound (a + t)
  lower_contact := restart_contact_null _ S.continuous_lower l S.path a S.lower_contact
  upper_contact := restart_contact_null _ S.continuous_upper S.path r a S.upper_contact

@[simp] theorem TwoWallSolution.restart_path {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (a t : ℝ≥0) :
    (S.restart a).path t = S.path (a + t) := rfl

@[simp] theorem TwoWallSolution.restart_lowerPush {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (a t : ℝ≥0) :
    (S.restart a).lowerPush t = S.lowerPush (a + t) - S.lowerPush a := rfl

@[simp] theorem TwoWallSolution.restart_upperPush {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (a t : ℝ≥0) :
    (S.restart a).upperPush t = S.upperPush (a + t) - S.upperPush a := rfl

theorem TwoWallSolution.restart_lower_measure {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (a : ℝ≥0) :
    (S.restart a).lowerPush.measure = S.lowerPush.measure.comap (fun t : ℝ≥0 => a + t) :=
  restartStieltjes_measure _ S.continuous_lower a

theorem TwoWallSolution.restart_upper_measure {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (a : ℝ≥0) :
    (S.restart a).upperPush.measure = S.upperPush.measure.comap (fun t : ℝ≥0 => a + t) :=
  restartStieltjes_measure _ S.continuous_upper a

theorem restartContinuous_twice (f : C(ℝ≥0, ℝ)) (a b : ℝ≥0) :
    restartContinuous (restartContinuous f a) b = restartContinuous f (a + b) := by
  ext t
  change f (a + (b + t)) = f (a + b + t)
  rw [add_assoc]

/-- Repeated deterministic restarts compose at the level of actual paths and pushes. -/
theorem TwoWallSolution.restart_cocycle {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (a b : ℝ≥0) :
    ((S.restart a).restart b).path = (S.restart (a + b)).path ∧
      ((S.restart a).restart b).lowerPush = (S.restart (a + b)).lowerPush ∧
      ((S.restart a).restart b).upperPush = (S.restart (a + b)).upperPush := by
  constructor
  · exact restartContinuous_twice S.path a b
  constructor
  · apply StieltjesFunction.ext
    intro t
    simp only [TwoWallSolution.restart_lowerPush, add_assoc]
    ring
  · apply StieltjesFunction.ext
    intro t
    simp only [TwoWallSolution.restart_upperPush, add_assoc]
    ring

/-- Future path agreement up to a deterministic duration follows from equality
of the restarted data on that duration. -/
theorem TwoWallSolution.restart_path_eq_of_prefix {z z' l l' r r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (R : TwoWallSolution z' l' r') (a b T : ℝ≥0)
    (hx : S.path a = R.path b)
    (hz : ∀ t, t ≤ T → z (a + t) - z a = z' (b + t) - z' b)
    (hl : ∀ t, t ≤ T → l (a + t) = l' (b + t))
    (hr : ∀ t, t ≤ T → r (a + t) = r' (b + t)) :
    ∀ t, t ≤ T → S.path (a + t) = R.path (b + t) := by
  apply (S.restart a).path_eq_of_prefix (R.restart b) T
  · intro t ht
    change z (a + t) - z a + S.path a = z' (b + t) - z' b + R.path b
    rw [hz t ht, hx]
  · exact hl
  · exact hr

end InterlacingDiffusions.Reflection
