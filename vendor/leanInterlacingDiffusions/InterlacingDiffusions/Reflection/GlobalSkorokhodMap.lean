module

public import InterlacingDiffusions.Reflection.CompactSkorokhodMap
public import InterlacingDiffusions.Reflection.GlobalExistence
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! The actual global two-wall map and its original-filtration adaptedness.
The checked global construction supplies a solution, and stopped uniqueness
identifies every compact restriction with the genuine compact path map.
All input data are admissible pointwise, with no almost-sure modification.
Only the regulator net is claimed adapted. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
namespace InterlacingDiffusions.Reflection

/-- Continuous input and walls strictly separated at every finite time, with
compatible initial value. -/
abbrev GlobalData :=
  {d : C(ℝ≥0, ℝ) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) //
    (∀ t, d.2.1 t < d.2.2 t) ∧ d.2.1 0 ≤ d.1 0 ∧ d.1 0 ≤ d.2.2 0}

def GlobalData.input (d : GlobalData) : C(ℝ≥0, ℝ) := d.val.1
def GlobalData.lower (d : GlobalData) : C(ℝ≥0, ℝ) := d.val.2.1
def GlobalData.upper (d : GlobalData) : C(ℝ≥0, ℝ) := d.val.2.2

/-- Choose an actual globally constructed solution, not a supplied witness. -/
def globalSolution (d : GlobalData) : TwoWallSolution d.input d.lower d.upper :=
  Classical.choice (exists_twoWallSolution_global d.input d.lower d.upper
    d.property.1 d.property.2.1 d.property.2.2)

def globalMap (d : GlobalData) : C(ℝ≥0, ℝ) := (globalSolution d).path

/-- Restrict the actual three data paths to a compact horizon. -/
def GlobalData.restrict (d : GlobalData) (T : ℝ≥0) : CompactData T :=
  ⟨(compactRestrict T d.input, (compactRestrict T d.lower, compactRestrict T d.upper)),
    ⟨(fun s => d.property.1 s), d.property.2.1, d.property.2.2⟩⟩

/-- The selected global path is independent of the actual solution witness. -/
theorem globalMap_eq_solution (d : GlobalData) (S : TwoWallSolution d.input d.lower d.upper) :
    globalMap d = S.path := (globalSolution d).path_unique S

/-- Freezing a restriction is exactly the checked deterministic stopped path. -/
theorem compactExtend_restrict (T : ℝ≥0) (f : C(ℝ≥0, ℝ)) :
    compactExtend (compactRestrict T f) = stoppedContinuous f T := by
  ext t
  rfl

/-- Every actual global solution restricts to the same genuine compact map.
The comparison stops the actual solution and uses path uniqueness. -/
theorem compactMap_restrict_eq_solution (d : GlobalData)
    (S : TwoWallSolution d.input d.lower d.upper) (T : ℝ≥0) :
    compactMap (d.restrict T) = compactRestrict T S.path := by
  let R := (S.stopped T).reframe
    (compactExtend_restrict T d.input).symm
    (compactExtend_restrict T d.lower).symm
    (compactExtend_restrict T d.upper).symm
  have h := compactMap_eq_solution (d.restrict T) R
  rw [h]
  ext s
  change S.path (min (s : ℝ≥0) T) = S.path s
  rw [min_eq_left s.property.2]

theorem compactMap_restrict_eq_globalMap (d : GlobalData) (T : ℝ≥0) :
    compactMap (d.restrict T) = compactRestrict T (globalMap d) :=
  compactMap_restrict_eq_solution d (globalSolution d) T

/-- Restriction is measurable in the actual continuous-map Borel spaces. -/
theorem measurable_globalData_restrict (T : ℝ≥0) :
    Measurable (fun d : GlobalData => d.restrict T) := by
  have hz : Measurable (fun d : GlobalData => compactRestrict T d.input) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (ContinuousMap.measurable_eval (s : ℝ≥0)).comp (measurable_fst.comp measurable_subtype_coe)
  have hl : Measurable (fun d : GlobalData => compactRestrict T d.lower) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (ContinuousMap.measurable_eval (s : ℝ≥0)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  have hr : Measurable (fun d : GlobalData => compactRestrict T d.upper) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (ContinuousMap.measurable_eval (s : ℝ≥0)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  exact (hz.prodMk (hl.prodMk hr)).subtype_mk

/-- Borel measurability of the actual global path. No global uniform metric
or unproved compact-open continuity of the nonlinear map is needed. -/
theorem measurable_globalMap : Measurable globalMap := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro T
  have h := (ContinuousMap.measurable_eval (⟨T, zero_le, le_rfl⟩ : CompactTime T)).comp
    ((measurable_compactMap T).comp (measurable_globalData_restrict T))
  have he : (fun d : GlobalData => globalMap d T) =
      (fun d : GlobalData => compactMap (d.restrict T) ⟨T, zero_le, le_rfl⟩) := by
    funext d
    rw [compactMap_restrict_eq_globalMap]
    rfl
  rw [he]
  exact h

/-- All prefix data form a measurable compact path triple at the cutoff,
using only component adaptedness and the supplied filtration monotonicity. -/
theorem measurable_globalData_restrict_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (D : Ω → GlobalData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) (T : ℝ≥0) :
    Measurable[F T] (fun ω => (D ω).restrict T) := by
  let : MeasurableSpace Ω := F T
  have hz' : Measurable (fun ω => compactRestrict T (D ω).input) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hz.measurable_le s.property.2
  have hl' : Measurable (fun ω => compactRestrict T (D ω).lower) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hl.measurable_le s.property.2
  have hr' : Measurable (fun ω => compactRestrict T (D ω).upper) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hr.measurable_le s.property.2
  exact (hz'.prodMk (hl'.prodMk hr')).subtype_mk

/-- The actual global path preserves adaptedness of the input and both walls. -/
theorem adapted_globalMap {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (D : Ω → GlobalData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) :
    Adapted F (fun t ω => globalMap (D ω) t) := by
  intro T
  have hd := measurable_globalData_restrict_of_adapted F D hz hl hr T
  have h := (ContinuousMap.measurable_eval (⟨T, zero_le, le_rfl⟩ : CompactTime T)).comp
    ((measurable_compactMap T).comp hd)
  have he : (fun ω => globalMap (D ω) T) =
      (fun ω => compactMap ((D ω).restrict T) ⟨T, zero_le, le_rfl⟩) := by
    funext ω
    rw [compactMap_restrict_eq_globalMap]
    rfl
  change Measurable[F T] (fun ω => globalMap (D ω) T)
  rw [he]
  exact h

/-- The actual signed regulator net is adapted by the solution decomposition.
This does not assert separate adaptedness of the two increasing regulators. -/
theorem adapted_globalRegulatorNet {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (D : Ω → GlobalData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) :
    Adapted F (fun t ω => (globalSolution (D ω)).lowerPush t -
      (globalSolution (D ω)).upperPush t) := by
  have hx := adapted_globalMap F D hz hl hr
  have he : (fun t ω => (globalSolution (D ω)).lowerPush t -
      (globalSolution (D ω)).upperPush t) =
      (fun t ω => globalMap (D ω) t - (D ω).input t) := by
    funext t ω
    change _ = (globalSolution (D ω)).path t - _
    rw [(globalSolution (D ω)).decomposition]
    ring
  rw [he]
  exact hx.sub hz

end InterlacingDiffusions.Reflection
