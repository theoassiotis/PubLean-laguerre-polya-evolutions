module

public import InterlacingDiffusions.Reflection.DataStability
public import InterlacingDiffusions.Reflection.Stopped
public import InterlacingDiffusions.Reflection.FiniteHorizon
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! The deterministic classical two-wall map on the closed unit time interval.
The domain consists of continuous strictly separated walls and a compatible
continuous input.  Measurability below concerns this deterministic path map. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal Topology

namespace InterlacingDiffusions.Reflection

abbrev SkorokhodTime := Icc (0 : ℝ≥0) 1

def skorokhodZero : SkorokhodTime := ⟨0, by simp⟩

/-- Unit-interval data `(input, (lower wall, upper wall))`, with the actual
strict-separation and compatible-initial-value conditions. -/
abbrev SkorokhodData :=
  {d : C(SkorokhodTime, ℝ) × (C(SkorokhodTime, ℝ) × C(SkorokhodTime, ℝ)) //
    (∀ s, d.2.1 s < d.2.2 s) ∧
      d.2.1 skorokhodZero ≤ d.1 skorokhodZero ∧
      d.1 skorokhodZero ≤ d.2.2 skorokhodZero}

def SkorokhodData.input (d : SkorokhodData) : C(SkorokhodTime, ℝ) := d.val.1
def SkorokhodData.lower (d : SkorokhodData) : C(SkorokhodTime, ℝ) := d.val.2.1
def SkorokhodData.upper (d : SkorokhodData) : C(SkorokhodTime, ℝ) := d.val.2.2

/-- Clamp time to the closed unit interval. -/
def unitClamp : C(ℝ≥0, SkorokhodTime) where
  toFun t := ⟨min t 1, ⟨zero_le, min_le_right _ _⟩⟩
  continuous_toFun := (continuous_id.min continuous_const).subtype_mk _

/-- Extend a unit-interval path by freezing its terminal value. -/
def unitExtend (f : C(SkorokhodTime, ℝ)) : C(ℝ≥0, ℝ) := f.comp unitClamp

@[simp] theorem unitExtend_apply (f : C(SkorokhodTime, ℝ)) (t : ℝ≥0) :
    unitExtend f t = f ⟨min t 1, ⟨zero_le, min_le_right _ _⟩⟩ := rfl

@[simp] theorem unitExtend_at (f : C(SkorokhodTime, ℝ)) (t : SkorokhodTime) :
    unitExtend f t = f t := by
  simp only [unitExtend_apply, min_eq_left t.property.2]

@[simp] theorem unitExtend_zero (f : C(SkorokhodTime, ℝ)) :
    unitExtend f 0 = f skorokhodZero := by
  simp [unitExtend_apply, skorokhodZero]

theorem stopped_unitExtend (f : C(SkorokhodTime, ℝ)) :
    stoppedContinuous (unitExtend f) 1 = unitExtend f := by
  ext t
  simp [unitExtend_apply]

theorem SkorokhodData.input_dist_le (d e : SkorokhodData) (s : SkorokhodTime) :
    dist (d.input s) (e.input s) ≤ dist d e :=
  (ContinuousMap.dist_apply_le_dist s).trans (le_max_left _ _)

theorem SkorokhodData.lower_dist_le (d e : SkorokhodData) (s : SkorokhodTime) :
    dist (d.lower s) (e.lower s) ≤ dist d e :=
  (ContinuousMap.dist_apply_le_dist s).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem SkorokhodData.upper_dist_le (d e : SkorokhodData) (s : SkorokhodTime) :
    dist (d.upper s) (e.upper s) ≤ dist d e :=
  (ContinuousMap.dist_apply_le_dist s).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Actual existence for the frozen extensions, obtained from finite-prefix
construction, with no solution included as an assumption on the data. -/
theorem SkorokhodData.exists_solution (d : SkorokhodData) :
    Nonempty (TwoWallSolution (unitExtend d.input)
      (unitExtend d.lower) (unitExtend d.upper)) := by
  obtain ⟨S⟩ := exists_twoWallSolution_on_prefix
    (unitExtend d.input) (unitExtend d.lower) (unitExtend d.upper) 1
    (fun t _ => d.property.1 (unitClamp t))
    (by rw [unitExtend_zero, unitExtend_zero]; exact d.property.2.1)
    (by rw [unitExtend_zero, unitExtend_zero]; exact d.property.2.2)
  exact ⟨S.reframe (stopped_unitExtend d.input)
    (stopped_unitExtend d.lower) (stopped_unitExtend d.upper)⟩

/-- A choice of an actual constructed solution; its path is choice independent. -/
def skorokhodSolution (d : SkorokhodData) :
    TwoWallSolution (unitExtend d.input) (unitExtend d.lower) (unitExtend d.upper) :=
  Classical.choice d.exists_solution

def unitRestrict (f : C(ℝ≥0, ℝ)) : C(SkorokhodTime, ℝ) where
  toFun s := f s
  continuous_toFun := f.continuous.comp continuous_subtype_val

/-- The genuine deterministic two-wall path map on the unit interval. -/
def skorokhodMap (d : SkorokhodData) : C(SkorokhodTime, ℝ) :=
  unitRestrict (skorokhodSolution d).path

@[simp] theorem skorokhodMap_apply (d : SkorokhodData) (s : SkorokhodTime) :
    skorokhodMap d s = (skorokhodSolution d).path s := rfl

/-- Any actual solution of the same frozen data has this same restricted path. -/
theorem skorokhodMap_eq_solution (d : SkorokhodData)
    (S : TwoWallSolution (unitExtend d.input) (unitExtend d.lower) (unitExtend d.upper)) :
    skorokhodMap d = unitRestrict S.path :=
  congrArg unitRestrict ((skorokhodSolution d).path_unique S)

/-- The deterministic map is 3-Lipschitz for the maximum of the three uniform
data distances.  This proves continuity of the actual selected output path. -/
theorem lipschitzWith_skorokhodMap : LipschitzWith 3 skorokhodMap := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro d e
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro s
  have h := (skorokhodSolution d).path_data_stability (skorokhodSolution e)
    (dist_nonneg (x := d) (y := e)) dist_nonneg dist_nonneg (s : ℝ≥0)
    (fun u _ => by
      simpa [unitExtend_apply, unitClamp, Real.dist_eq] using d.input_dist_le e (unitClamp u))
    (fun u _ => by
      simpa [unitExtend_apply, unitClamp, Real.dist_eq] using d.lower_dist_le e (unitClamp u))
    (fun u _ => by
      simpa [unitExtend_apply, unitClamp, Real.dist_eq] using d.upper_dist_le e (unitClamp u))
  change |(skorokhodSolution d).path s - (skorokhodSolution e).path s| ≤ _
  calc
    _ ≤ 2 * dist d e + max (dist d e) (dist d e) := h
    _ = (3 : ℝ≥0) * dist d e := by simp only [max_self, NNReal.coe_ofNat]; ring

theorem continuous_skorokhodMap : Continuous skorokhodMap :=
  lipschitzWith_skorokhodMap.continuous

/-- Borel measurability of the actual deterministic map on admissible data. -/
theorem measurable_skorokhodMap : Measurable skorokhodMap :=
  continuous_skorokhodMap.measurable

/-- Equality of all three data on a prefix gives equality of the reflected paths
on that prefix.  This is deterministic nonanticipativity. -/
theorem skorokhodMap_eq_of_prefix (d e : SkorokhodData) (t : SkorokhodTime)
    (hinput : ∀ s : SkorokhodTime, s ≤ t → d.input s = e.input s)
    (hlower : ∀ s : SkorokhodTime, s ≤ t → d.lower s = e.lower s)
    (hupper : ∀ s : SkorokhodTime, s ≤ t → d.upper s = e.upper s) :
    ∀ s : SkorokhodTime, s ≤ t → skorokhodMap d s = skorokhodMap e s := by
  have hp := (skorokhodSolution d).path_eq_of_prefix (skorokhodSolution e) (t : ℝ≥0)
    (fun u hu => by
      let s : SkorokhodTime := ⟨u, ⟨zero_le, hu.trans t.property.2⟩⟩
      have hs : s ≤ t := hu
      simpa only [← unitExtend_at d.input s, ← unitExtend_at e.input s] using hinput s hs)
    (fun u hu => by
      let s : SkorokhodTime := ⟨u, ⟨zero_le, hu.trans t.property.2⟩⟩
      have hs : s ≤ t := hu
      simpa only [← unitExtend_at d.lower s, ← unitExtend_at e.lower s] using hlower s hs)
    (fun u hu => by
      let s : SkorokhodTime := ⟨u, ⟨zero_le, hu.trans t.property.2⟩⟩
      have hs : s ≤ t := hu
      simpa only [← unitExtend_at d.upper s, ← unitExtend_at e.upper s] using hupper s hs)
  intro s hs
  exact hp s hs

end InterlacingDiffusions.Reflection
