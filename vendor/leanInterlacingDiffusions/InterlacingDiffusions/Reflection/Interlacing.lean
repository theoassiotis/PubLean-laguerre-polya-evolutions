module

public import InterlacingDiffusions.Basic
public import InterlacingDiffusions.Reflection.FiniteHorizon
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Deterministic coordinate reflection between a supplied live continuous Y
level on a closed finite prefix.  Actual regulators and their contact measures
are retained.  No Brownian driver, killing-time extension, or SDE is asserted. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal Topology

namespace InterlacingDiffusions.Reflection

/-- An actual classical solution with one lower wall. -/
structure LowerWallSolution (z l : C(ℝ≥0, ℝ)) where
  path : C(ℝ≥0, ℝ)
  push : StieltjesFunction ℝ≥0
  continuous_push : Continuous push
  push_zero : push 0 = 0
  decomposition : ∀ t, path t = z t + push t
  lower_bound : ∀ t, l t ≤ path t
  contact : push.measure {t | l t < path t} = 0

/-- An actual classical solution with one upper wall; the push is its increasing
nonnegative magnitude, subtracted in the path decomposition. -/
structure UpperWallSolution (z r : C(ℝ≥0, ℝ)) where
  path : C(ℝ≥0, ℝ)
  push : StieltjesFunction ℝ≥0
  continuous_push : Continuous push
  push_zero : push 0 = 0
  decomposition : ∀ t, path t = z t - push t
  upper_bound : ∀ t, path t ≤ r t
  contact : push.measure {t | path t < r t} = 0

def lowerWallSolution (z l : C(ℝ≥0, ℝ)) (hinit : l 0 ≤ z 0) : LowerWallSolution z l where
  path := ⟨lowerPath z l, continuous_lowerPath z l⟩
  push := lowerRegulatorStieltjes z l
  continuous_push := continuous_lowerRegulator z l
  push_zero := lowerRegulator_zero z l hinit
  decomposition _ := rfl
  lower_bound := le_lowerPath z l
  contact := lowerRegulatorMeasure_noncontact z l

def upperWallSolution (z r : C(ℝ≥0, ℝ)) (hinit : z 0 ≤ r 0) : UpperWallSolution z r where
  path := ⟨upperPath z r, continuous_upperPath z r⟩
  push := lowerRegulatorStieltjes (-z) (-r)
  continuous_push := continuous_upperRegulator z r
  push_zero := upperRegulator_zero z r hinit
  decomposition t := by
    simp [upperPath, upperCorrection, upperRegulator, lowerRegulatorStieltjes, sub_eq_add_neg]
  upper_bound := upperPath_le z r
  contact := upperRegulatorMeasure_noncontact z r

/-- Every coordinate of the greater-Y convention is reflected between its two
adjacent supplied Y paths.  This includes the vacuous `n = 0` case. -/
theorem exists_greaterY_reflection {n : ℕ}
    (z : Fin n → C(ℝ≥0, ℝ)) (Y : Fin (n + 1) → C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (hY : ∀ t, t ≤ T → StrictMono (fun i => Y i t))
    (hinit : greaterYInterlaces (fun i => z i 0) (fun i => Y i 0)) :
    Nonempty (∀ i : Fin n, TwoWallSolution (stoppedContinuous (z i) T)
      (stoppedContinuous (Y i.castSucc) T) (stoppedContinuous (Y i.succ) T)) := by
  classical
  exact ⟨fun i => Classical.choice (exists_twoWallSolution_on_prefix
    (z i) (Y i.castSucc) (Y i.succ) T
    (fun t ht => hY t ht (show i.castSucc < i.succ by simp))
    (hinit i).1 (hinit i).2)⟩

/-- The actual coordinate family stays in the source greater-Y interlacing
carrier throughout the supplied live prefix. -/
theorem greaterY_reflection_interlaces {n : ℕ}
    {z : Fin n → C(ℝ≥0, ℝ)} {Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (S : ∀ i : Fin n, TwoWallSolution (stoppedContinuous (z i) T)
      (stoppedContinuous (Y i.castSucc) T) (stoppedContinuous (Y i.succ) T))
    (t : ℝ≥0) (ht : t ≤ T) :
    greaterYInterlaces (fun i => (S i).path t) (fun i => Y i t) := by
  intro i
  constructor
  · simpa only [stoppedContinuous_apply, min_eq_left ht] using (S i).lower_bound t
  · simpa only [stoppedContinuous_apply, min_eq_left ht] using (S i).upper_bound t

/-- The equal-size convention with positive Y size: all but the last X
coordinate have two walls; the last has only the lower Y wall. -/
structure EqualReflection {n : ℕ}
    (z Y : Fin (n + 1) → C(ℝ≥0, ℝ)) (T : ℝ≥0) where
  interior : ∀ i : Fin n, TwoWallSolution (stoppedContinuous (z i.castSucc) T)
    (stoppedContinuous (Y i.castSucc) T) (stoppedContinuous (Y i.succ) T)
  last : LowerWallSolution (stoppedContinuous (z (Fin.last n)) T)
    (stoppedContinuous (Y (Fin.last n)) T)

def EqualReflection.paths {n : ℕ} {z Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (S : EqualReflection z Y T) : Fin (n + 1) → C(ℝ≥0, ℝ) :=
  Fin.snoc (fun i => (S.interior i).path) S.last.path

theorem exists_equal_reflection {n : ℕ}
    (z Y : Fin (n + 1) → C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (hY : ∀ t, t ≤ T → StrictMono (fun i => Y i t))
    (hinit : equalInterlaces (fun i => z i 0) (fun i => Y i 0)) :
    Nonempty (EqualReflection z Y T) := by
  classical
  exact ⟨{
    interior := fun i => Classical.choice (exists_twoWallSolution_on_prefix
      (z i.castSucc) (Y i.castSucc) (Y i.succ) T
      (fun t ht => hY t ht (show i.castSucc < i.succ by simp))
      (hinit.1 i.castSucc) (hinit.2 i.castSucc i.succ (by simp)))
    last := lowerWallSolution _ _ (by simpa using hinit.1 (Fin.last n)) }⟩

theorem EqualReflection.interlaces {n : ℕ} {z Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (S : EqualReflection z Y T) (t : ℝ≥0) (ht : t ≤ T) :
    equalInterlaces (fun i => S.paths i t) (fun i => Y i t) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [EqualReflection.paths, stoppedContinuous_apply, min_eq_left ht]
        using S.last.lower_bound t
    · simpa [EqualReflection.paths, stoppedContinuous_apply, min_eq_left ht]
        using (S.interior j).lower_bound t
  · intro i j hij
    have hi : i.val < n := by have hj := j.isLt; omega
    let k : Fin n := ⟨i.val, hi⟩
    have hik : i = k.castSucc := Fin.ext rfl
    have hjk : j = k.succ := Fin.ext (by dsimp [k]; omega)
    rw [hik, hjk]
    simpa [EqualReflection.paths, stoppedContinuous_apply, min_eq_left ht]
      using (S.interior k).upper_bound t

/-- The unequal-size convention with positive Y size.  The outer X coordinates
have respectively only an upper wall and only a lower wall. -/
structure UnequalReflection {n : ℕ}
    (z : Fin (n + 2) → C(ℝ≥0, ℝ)) (Y : Fin (n + 1) → C(ℝ≥0, ℝ)) (T : ℝ≥0) where
  first : UpperWallSolution (stoppedContinuous (z 0) T) (stoppedContinuous (Y 0) T)
  interior : ∀ i : Fin n, TwoWallSolution (stoppedContinuous (z i.succ.castSucc) T)
    (stoppedContinuous (Y i.castSucc) T) (stoppedContinuous (Y i.succ) T)
  last : LowerWallSolution (stoppedContinuous (z (Fin.last (n + 1))) T)
    (stoppedContinuous (Y (Fin.last n)) T)

def UnequalReflection.paths {n : ℕ} {z : Fin (n + 2) → C(ℝ≥0, ℝ)}
    {Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (S : UnequalReflection z Y T) : Fin (n + 2) → C(ℝ≥0, ℝ) :=
  Fin.cons S.first.path (Fin.snoc (fun i => (S.interior i).path) S.last.path)

@[simp] theorem UnequalReflection.paths_zero {n : ℕ} {z : Fin (n + 2) → C(ℝ≥0, ℝ)}
    {Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0} (S : UnequalReflection z Y T) :
    S.paths 0 = S.first.path := by simp [UnequalReflection.paths]

@[simp] theorem UnequalReflection.paths_interior {n : ℕ} {z : Fin (n + 2) → C(ℝ≥0, ℝ)}
    {Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0} (S : UnequalReflection z Y T) (i : Fin n) :
    S.paths i.castSucc.succ = (S.interior i).path := by
  simp [UnequalReflection.paths]

@[simp] theorem UnequalReflection.paths_last {n : ℕ} {z : Fin (n + 2) → C(ℝ≥0, ℝ)}
    {Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0} (S : UnequalReflection z Y T) :
    S.paths (Fin.last (n + 1)) = S.last.path := by
  change S.paths (Fin.last n).succ = S.last.path
  simp [UnequalReflection.paths]

theorem exists_unequal_reflection {n : ℕ}
    (z : Fin (n + 2) → C(ℝ≥0, ℝ)) (Y : Fin (n + 1) → C(ℝ≥0, ℝ)) (T : ℝ≥0)
    (hY : ∀ t, t ≤ T → StrictMono (fun i => Y i t))
    (hinit : unequalInterlaces (fun i => z i 0) (fun i => Y i 0)) :
    Nonempty (UnequalReflection z Y T) := by
  classical
  exact ⟨{
    first := upperWallSolution _ _ (by simpa [lower] using (hinit 0).1)
    interior := fun i => Classical.choice (exists_twoWallSolution_on_prefix
      (z i.succ.castSucc) (Y i.castSucc) (Y i.succ) T
      (fun t ht => hY t ht (show i.castSucc < i.succ by simp))
      (by simpa [upper] using (hinit i.castSucc).2)
      (by simpa [lower] using (hinit i.succ).1))
    last := lowerWallSolution _ _ (by simpa [upper] using (hinit (Fin.last n)).2) }⟩

theorem UnequalReflection.interlaces {n : ℕ} {z : Fin (n + 2) → C(ℝ≥0, ℝ)}
    {Y : Fin (n + 1) → C(ℝ≥0, ℝ)} {T : ℝ≥0}
    (S : UnequalReflection z Y T) (t : ℝ≥0) (ht : t ≤ T) :
    unequalInterlaces (fun i => S.paths i t) (fun i => Y i t) := by
  intro i
  constructor
  · change S.paths i.castSucc t ≤ Y i t
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [stoppedContinuous_apply, min_eq_left ht] using S.first.upper_bound t
    · simpa [stoppedContinuous_apply, min_eq_left ht]
        using (S.interior j).upper_bound t
  · change Y i t ≤ S.paths i.succ t
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [stoppedContinuous_apply, min_eq_left ht] using S.last.lower_bound t
    · simpa [stoppedContinuous_apply, min_eq_left ht]
        using (S.interior j).lower_bound t

end InterlacingDiffusions.Reflection
