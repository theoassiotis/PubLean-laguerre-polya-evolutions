module

public import InterlacingDiffusions.Reflection.DataStability
public import InterlacingDiffusions.Reflection.Stopped
public import InterlacingDiffusions.Reflection.FiniteHorizon
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! The deterministic classical two-wall map on an arbitrary compact time interval.
Generalizes the checked unit-horizon SkorokhodMap construction, including T=0.
The domain consists of continuous strictly separated walls and a compatible
continuous input.  Measurability below concerns this deterministic path map. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal Topology

namespace InterlacingDiffusions.Reflection

abbrev CompactTime (T : ℝ≥0) := Icc (0 : ℝ≥0) T

variable {T : ℝ≥0}

def compactZero (T : ℝ≥0) : CompactTime T := ⟨0, by simp⟩

/-- Compact-interval data `(input, (lower wall, upper wall))`, with the actual
strict-separation and compatible-initial-value conditions. -/
abbrev CompactData (T : ℝ≥0) :=
  {d : C(CompactTime T, ℝ) × (C(CompactTime T, ℝ) × C(CompactTime T, ℝ)) //
    (∀ s, d.2.1 s < d.2.2 s) ∧
      d.2.1 (compactZero T) ≤ d.1 (compactZero T) ∧
      d.1 (compactZero T) ≤ d.2.2 (compactZero T)}

def CompactData.input (d : CompactData T) : C(CompactTime T, ℝ) := d.val.1
def CompactData.lower (d : CompactData T) : C(CompactTime T, ℝ) := d.val.2.1
def CompactData.upper (d : CompactData T) : C(CompactTime T, ℝ) := d.val.2.2

/-- Clamp time to the closed compact interval. -/
def compactClamp (T : ℝ≥0) : C(ℝ≥0, CompactTime T) where
  toFun t := ⟨min t T, ⟨zero_le, min_le_right _ _⟩⟩
  continuous_toFun := (continuous_id.min continuous_const).subtype_mk _

/-- Extend a compact-interval path by freezing its terminal value. -/
def compactExtend (f : C(CompactTime T, ℝ)) : C(ℝ≥0, ℝ) := f.comp (compactClamp T)

@[simp] theorem compactExtend_apply (f : C(CompactTime T, ℝ)) (t : ℝ≥0) :
    compactExtend f t = f ⟨min t T, ⟨zero_le, min_le_right _ _⟩⟩ := rfl

@[simp] theorem compactExtend_at (f : C(CompactTime T, ℝ)) (t : CompactTime T) :
    compactExtend f t = f t := by
  simp only [compactExtend_apply, min_eq_left t.property.2]

@[simp] theorem compactExtend_zero (f : C(CompactTime T, ℝ)) :
    compactExtend f 0 = f (compactZero T) := by
  simp [compactExtend_apply, compactZero]

theorem stopped_compactExtend (f : C(CompactTime T, ℝ)) :
    stoppedContinuous (compactExtend f) T = compactExtend f := by
  ext t
  simp [compactExtend_apply]

theorem CompactData.input_dist_le (d e : CompactData T) (s : CompactTime T) :
    dist (d.input s) (e.input s) ≤ dist d e :=
  (ContinuousMap.dist_apply_le_dist s).trans (le_max_left _ _)

theorem CompactData.lower_dist_le (d e : CompactData T) (s : CompactTime T) :
    dist (d.lower s) (e.lower s) ≤ dist d e :=
  (ContinuousMap.dist_apply_le_dist s).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem CompactData.upper_dist_le (d e : CompactData T) (s : CompactTime T) :
    dist (d.upper s) (e.upper s) ≤ dist d e :=
  (ContinuousMap.dist_apply_le_dist s).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Actual existence for the frozen extensions, obtained from finite-prefix
construction, with no solution included as an assumption on the data. -/
theorem CompactData.exists_solution (d : CompactData T) :
    Nonempty (TwoWallSolution (compactExtend d.input)
      (compactExtend d.lower) (compactExtend d.upper)) := by
  obtain ⟨S⟩ := exists_twoWallSolution_on_prefix
    (compactExtend d.input) (compactExtend d.lower) (compactExtend d.upper) T
    (fun t _ => d.property.1 ((compactClamp T) t))
    (by rw [compactExtend_zero, compactExtend_zero]; exact d.property.2.1)
    (by rw [compactExtend_zero, compactExtend_zero]; exact d.property.2.2)
  exact ⟨S.reframe (stopped_compactExtend d.input)
    (stopped_compactExtend d.lower) (stopped_compactExtend d.upper)⟩

/-- A choice of an actual constructed solution; its path is choice independent. -/
def compactSolution (d : CompactData T) :
    TwoWallSolution (compactExtend d.input) (compactExtend d.lower) (compactExtend d.upper) :=
  Classical.choice d.exists_solution

def compactRestrict (T : ℝ≥0) (f : C(ℝ≥0, ℝ)) : C(CompactTime T, ℝ) where
  toFun s := f s
  continuous_toFun := f.continuous.comp continuous_subtype_val

/-- The genuine deterministic two-wall path map on the compact interval. -/
def compactMap (d : CompactData T) : C(CompactTime T, ℝ) :=
  compactRestrict T (compactSolution d).path

@[simp] theorem compactMap_apply (d : CompactData T) (s : CompactTime T) :
    compactMap d s = (compactSolution d).path s := rfl

/-- Any actual solution of the same frozen data has this same restricted path. -/
theorem compactMap_eq_solution (d : CompactData T)
    (S : TwoWallSolution (compactExtend d.input) (compactExtend d.lower) (compactExtend d.upper)) :
    compactMap d = compactRestrict T S.path :=
  congrArg (compactRestrict T) ((compactSolution d).path_unique S)

/-- The deterministic map is 3-Lipschitz for the maximum of the three uniform
data distances.  This proves continuity of the actual selected output path. -/
theorem lipschitzWith_compactMap (T : ℝ≥0) : LipschitzWith 3 (compactMap (T := T)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro d e
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro s
  have h := (compactSolution d).path_data_stability (compactSolution e)
    (dist_nonneg (x := d) (y := e)) dist_nonneg dist_nonneg (s : ℝ≥0)
    (fun u _ => by
      simpa [compactExtend_apply, compactClamp, Real.dist_eq] using d.input_dist_le e ((compactClamp T) u))
    (fun u _ => by
      simpa [compactExtend_apply, compactClamp, Real.dist_eq] using d.lower_dist_le e ((compactClamp T) u))
    (fun u _ => by
      simpa [compactExtend_apply, compactClamp, Real.dist_eq] using d.upper_dist_le e ((compactClamp T) u))
  change |(compactSolution d).path s - (compactSolution e).path s| ≤ _
  calc
    _ ≤ 2 * dist d e + max (dist d e) (dist d e) := h
    _ = (3 : ℝ≥0) * dist d e := by simp only [max_self, NNReal.coe_ofNat]; ring

theorem continuous_compactMap (T : ℝ≥0) : Continuous (compactMap (T := T)) :=
  (lipschitzWith_compactMap T).continuous

/-- Borel measurability of the actual deterministic map on admissible data. -/
theorem measurable_compactMap (T : ℝ≥0) : Measurable (compactMap (T := T)) :=
  (continuous_compactMap T).measurable

/-- Equality of all three data on a prefix gives equality of the reflected paths
on that prefix.  This is deterministic nonanticipativity. -/
theorem compactMap_eq_of_prefix (d e : CompactData T) (t : CompactTime T)
    (hinput : ∀ s : CompactTime T, s ≤ t → d.input s = e.input s)
    (hlower : ∀ s : CompactTime T, s ≤ t → d.lower s = e.lower s)
    (hupper : ∀ s : CompactTime T, s ≤ t → d.upper s = e.upper s) :
    ∀ s : CompactTime T, s ≤ t → compactMap d s = compactMap e s := by
  have hp := (compactSolution d).path_eq_of_prefix (compactSolution e) (t : ℝ≥0)
    (fun u hu => by
      let s : CompactTime T := ⟨u, ⟨zero_le, hu.trans t.property.2⟩⟩
      have hs : s ≤ t := hu
      simpa only [← compactExtend_at d.input s, ← compactExtend_at e.input s] using hinput s hs)
    (fun u hu => by
      let s : CompactTime T := ⟨u, ⟨zero_le, hu.trans t.property.2⟩⟩
      have hs : s ≤ t := hu
      simpa only [← compactExtend_at d.lower s, ← compactExtend_at e.lower s] using hlower s hs)
    (fun u hu => by
      let s : CompactTime T := ⟨u, ⟨zero_le, hu.trans t.property.2⟩⟩
      have hs : s ≤ t := hu
      simpa only [← compactExtend_at d.upper s, ← compactExtend_at e.upper s] using hupper s hs)
  intro s hs
  exact hp s hs

end InterlacingDiffusions.Reflection
