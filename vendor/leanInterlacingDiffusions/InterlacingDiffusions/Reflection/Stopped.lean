module

public import InterlacingDiffusions.Reflection.TwoWallUniqueness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Deterministic stopping and prefix locality for actual two-wall solutions.
The time cutoff is deterministic; no probabilistic stopping theorem is asserted. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Freeze an actual Stieltjes function at the given time. -/
def stoppedStieltjes (k : StieltjesFunction ℝ≥0) (T : ℝ≥0) : StieltjesFunction ℝ≥0 where
  toFun t := k (min t T)
  mono' := k.mono.comp (fun _ _ h => min_le_min h le_rfl)
  right_continuous' t := by
    have hc : ContinuousWithinAt (fun s : ℝ≥0 => min s T) (Ici t) t :=
      (continuous_id.min continuous_const).continuousAt.continuousWithinAt
    exact (k.right_continuous (min t T)).comp (f := fun s : ℝ≥0 => min s T) (x := t) hc
      (fun s hs => show min t T ≤ min s T from min_le_min hs le_rfl)

@[simp]
theorem stoppedStieltjes_apply (k : StieltjesFunction ℝ≥0) (T t : ℝ≥0) :
    stoppedStieltjes k T t = k (min t T) := rfl

theorem stieltjes_measure_Iic_nnreal (k : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    k.measure (Iic t) = ENNReal.ofReal (k t - k 0) := by
  have hset : Iic t = Icc 0 t := by ext s; simp
  rw [hset, k.measure_Icc,
    leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)]

instance isFiniteMeasure_stoppedStieltjes (k : StieltjesFunction ℝ≥0) (T : ℝ≥0) :
    IsFiniteMeasure (stoppedStieltjes k T).measure := by
  apply StieltjesFunction.isFiniteMeasure_of_forall_abs_le
    (C := max |k 0| |k T|)
  intro t
  apply abs_le.mpr
  have hlo : k 0 ≤ k (min t T) := k.mono (show 0 ≤ min t T from zero_le)
  have hhi : k (min t T) ≤ k T := k.mono (min_le_right _ _)
  have hl0 := neg_abs_le (k 0)
  have hhT := le_abs_self (k T)
  have hm0 := le_max_left |k 0| |k T|
  have hmT := le_max_right |k 0| |k T|
  change -max |k 0| |k T| ≤ k (min t T) ∧ k (min t T) ≤ max |k 0| |k T|
  constructor <;> linarith

/-- Stopping a Stieltjes function restricts its actual measure to the cutoff prefix. -/
theorem stoppedStieltjes_measure (k : StieltjesFunction ℝ≥0) (T : ℝ≥0) :
    (stoppedStieltjes k T).measure = k.measure.restrict (Iic T) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Iic,
    stieltjes_measure_Iic_nnreal, stieltjes_measure_Iic_nnreal]
  simp

theorem stoppedStieltjes_measure_Ioc (k : StieltjesFunction ℝ≥0) (T a b : ℝ≥0) :
    (stoppedStieltjes k T).measure (Ioc a b) =
      ENNReal.ofReal (k (min b T) - k (min a T)) :=
  (stoppedStieltjes k T).measure_Ioc a b

theorem continuous_stoppedStieltjes (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (T : ℝ≥0) : Continuous (stoppedStieltjes k T) :=
  hk.comp (continuous_id.min continuous_const)

/-- Freeze a continuous path at the cutoff. -/
def stoppedContinuous (f : C(ℝ≥0, ℝ)) (T : ℝ≥0) : C(ℝ≥0, ℝ) where
  toFun t := f (min t T)
  continuous_toFun := f.continuous.comp (continuous_id.min continuous_const)

@[simp]
theorem stoppedContinuous_apply (f : C(ℝ≥0, ℝ)) (T t : ℝ≥0) :
    stoppedContinuous f T t = f (min t T) := rfl

theorem stoppedContinuous_eq_of_prefix (f g : C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (hfg : ∀ t, t ≤ T → f t = g t) : stoppedContinuous f T = stoppedContinuous g T := by
  ext t
  exact hfg _ (min_le_right _ _)

theorem stopped_contact_null (k : StieltjesFunction ℝ≥0)
    (f g : C(ℝ≥0, ℝ)) (T : ℝ≥0) (hnull : k.measure {t | f t < g t} = 0) :
    (stoppedStieltjes k T).measure
      {t | stoppedContinuous f T t < stoppedContinuous g T t} = 0 := by
  rw [stoppedStieltjes_measure, Measure.restrict_apply
    (isOpen_lt (stoppedContinuous f T).continuous (stoppedContinuous g T).continuous).measurableSet]
  apply measure_mono_null _ hnull
  intro t ht
  have hg : f (min t T) < g (min t T) := ht.1
  change f t < g t
  have hle : t ≤ T := ht.2
  simpa only [min_eq_left hle] using hg

/-- Stop an actual solution, including its input, walls, and both regulator measures. -/
def TwoWallSolution.stopped {z l r : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l r)
    (T : ℝ≥0) : TwoWallSolution (stoppedContinuous z T)
      (stoppedContinuous l T) (stoppedContinuous r T) where
  path := stoppedContinuous S.path T
  lowerPush := stoppedStieltjes S.lowerPush T
  upperPush := stoppedStieltjes S.upperPush T
  continuous_lower := continuous_stoppedStieltjes _ S.continuous_lower T
  continuous_upper := continuous_stoppedStieltjes _ S.continuous_upper T
  lower_zero := by simpa using S.lower_zero
  upper_zero := by simpa using S.upper_zero
  decomposition t := S.decomposition (min t T)
  lower_bound t := S.lower_bound (min t T)
  upper_bound t := S.upper_bound (min t T)
  lower_contact := stopped_contact_null _ l S.path T S.lower_contact
  upper_contact := stopped_contact_null _ S.path r T S.upper_contact

/-- Reindex equal inputs and walls without changing the path or regulators. -/
def TwoWallSolution.reframe {z z' l l' r r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (hz : z = z') (hl : l = l') (hr : r = r') :
    TwoWallSolution z' l' r' where
  path := S.path
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  continuous_lower := S.continuous_lower
  continuous_upper := S.continuous_upper
  lower_zero := S.lower_zero
  upper_zero := S.upper_zero
  decomposition t := by rw [← hz]; exact S.decomposition t
  lower_bound t := by rw [← hl]; exact S.lower_bound t
  upper_bound t := by rw [← hr]; exact S.upper_bound t
  lower_contact := by rw [← hl]; exact S.lower_contact
  upper_contact := by rw [← hr]; exact S.upper_contact

/-- Two supplied solutions depend only on their input and walls up to the cutoff. -/
theorem TwoWallSolution.path_eq_of_prefix {z z' l l' r r' : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (S' : TwoWallSolution z' l' r') (T : ℝ≥0)
    (hz : ∀ t, t ≤ T → z t = z' t) (hl : ∀ t, t ≤ T → l t = l' t)
    (hr : ∀ t, t ≤ T → r t = r' t) :
    ∀ t, t ≤ T → S.path t = S'.path t := by
  have hz' := stoppedContinuous_eq_of_prefix z z' T hz
  have hl' := stoppedContinuous_eq_of_prefix l l' T hl
  have hr' := stoppedContinuous_eq_of_prefix r r' T hr
  have hpath := (S.stopped T).path_unique
    ((S'.stopped T).reframe hz'.symm hl'.symm hr'.symm)
  intro t ht
  have h := congrArg (fun f : C(ℝ≥0, ℝ) => f t) hpath
  change S.path (min t T) = S'.path (min t T) at h
  simpa only [min_eq_left ht] using h

end InterlacingDiffusions.Reflection
