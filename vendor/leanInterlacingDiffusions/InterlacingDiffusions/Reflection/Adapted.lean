module

public import InterlacingDiffusions.Reflection.SkorokhodMap
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! Adaptedness of the actual deterministic two-wall map with random input and
random walls, on the closed unit time interval.  These are path-space and
filtration statements; no stochastic integral or reflected SDE is asserted. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Clamp unit-interval time to a deterministic prefix endpoint. -/
def prefixClamp (t : SkorokhodTime) : C(SkorokhodTime, SkorokhodTime) where
  toFun s := ⟨min (s : ℝ≥0) (t : ℝ≥0),
    ⟨zero_le, (min_le_left _ _).trans s.property.2⟩⟩
  continuous_toFun :=
    (continuous_subtype_val.min continuous_const).subtype_mk _

theorem prefixClamp_le (t s : SkorokhodTime) : prefixClamp t s ≤ t :=
  min_le_right _ _

theorem prefixClamp_of_le (t s : SkorokhodTime) (hs : s ≤ t) : prefixClamp t s = s := by
  apply Subtype.ext
  exact min_eq_left hs

@[simp] theorem prefixClamp_zero (t : SkorokhodTime) :
    prefixClamp t skorokhodZero = skorokhodZero :=
  prefixClamp_of_le t skorokhodZero (show (0 : ℝ≥0) ≤ t from zero_le)

/-- Freeze all three actual data paths at the same prefix endpoint. -/
def stoppedSkorokhodData (d : SkorokhodData) (t : SkorokhodTime) : SkorokhodData :=
  ⟨(d.input.comp (prefixClamp t),
    (d.lower.comp (prefixClamp t), d.upper.comp (prefixClamp t))), by
    constructor
    · intro s
      exact d.property.1 (prefixClamp t s)
    · constructor
      · change d.lower (prefixClamp t skorokhodZero) ≤ d.input (prefixClamp t skorokhodZero)
        rw [prefixClamp_zero]
        exact d.property.2.1
      · change d.input (prefixClamp t skorokhodZero) ≤ d.upper (prefixClamp t skorokhodZero)
        rw [prefixClamp_zero]
        exact d.property.2.2⟩

@[simp] theorem stoppedSkorokhodData_input (d : SkorokhodData) (t s : SkorokhodTime) :
    (stoppedSkorokhodData d t).input s = d.input (prefixClamp t s) := rfl

@[simp] theorem stoppedSkorokhodData_lower (d : SkorokhodData) (t s : SkorokhodTime) :
    (stoppedSkorokhodData d t).lower s = d.lower (prefixClamp t s) := rfl

@[simp] theorem stoppedSkorokhodData_upper (d : SkorokhodData) (t s : SkorokhodTime) :
    (stoppedSkorokhodData d t).upper s = d.upper (prefixClamp t s) := rfl

/-- The value of the actual reflected path uses only the three data prefixes. -/
theorem skorokhodMap_stopped_eq_at (d : SkorokhodData) (t : SkorokhodTime) :
    skorokhodMap d t = skorokhodMap (stoppedSkorokhodData d t) t := by
  apply skorokhodMap_eq_of_prefix d (stoppedSkorokhodData d t) t
    (fun s hs => by rw [stoppedSkorokhodData_input, prefixClamp_of_le t s hs])
    (fun s hs => by rw [stoppedSkorokhodData_lower, prefixClamp_of_le t s hs])
    (fun s hs => by rw [stoppedSkorokhodData_upper, prefixClamp_of_le t s hs]) t le_rfl

/-- Coordinate adaptedness yields measurability of the entire frozen data
triple with respect to the sigma-algebra at the cutoff. -/
theorem measurable_stoppedSkorokhodData {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration SkorokhodTime m) (D : Ω → SkorokhodData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) (t : SkorokhodTime) :
    Measurable[F t] (fun ω => stoppedSkorokhodData (D ω) t) := by
  let : MeasurableSpace Ω := F t
  have hz' : Measurable (fun ω => (D ω).input.comp (prefixClamp t)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hz.measurable_le (prefixClamp_le t s)
  have hl' : Measurable (fun ω => (D ω).lower.comp (prefixClamp t)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hl.measurable_le (prefixClamp_le t s)
  have hr' : Measurable (fun ω => (D ω).upper.comp (prefixClamp t)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact hr.measurable_le (prefixClamp_le t s)
  exact (hz'.prodMk (hl'.prodMk hr')).subtype_mk

/-- The genuine two-wall path map preserves adaptedness of continuous input
and continuous random walls in the common supplied filtration. -/
theorem adapted_skorokhodMap {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration SkorokhodTime m) (D : Ω → SkorokhodData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) :
    Adapted F (fun t ω => skorokhodMap (D ω) t) := by
  intro t
  have hd := measurable_stoppedSkorokhodData F D hz hl hr t
  have hx := (ContinuousMap.measurable_eval t).comp (measurable_skorokhodMap.comp hd)
  have he : (fun ω => skorokhodMap (D ω) t) =
      (fun ω => skorokhodMap (stoppedSkorokhodData (D ω) t) t) :=
    funext fun ω => skorokhodMap_stopped_eq_at (D ω) t
  change Measurable[F t] (fun ω => skorokhodMap (D ω) t)
  rw [he]
  exact hx

/-- A measurable random data triple yields a measurable actual reflected path. -/
theorem measurable_skorokhodMap_comp {Ω : Type*} [MeasurableSpace Ω]
    {D : Ω → SkorokhodData} (hD : Measurable D) :
    Measurable (fun ω => skorokhodMap (D ω)) :=
  measurable_skorokhodMap.comp hD

/-- The actual continuous random data triple is measurable whenever its three
coordinate processes are adapted. -/
theorem measurable_skorokhodData_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration SkorokhodTime m) (D : Ω → SkorokhodData)
    (hz : Adapted F (fun t ω => (D ω).input t))
    (hl : Adapted F (fun t ω => (D ω).lower t))
    (hr : Adapted F (fun t ω => (D ω).upper t)) : Measurable[m] D := by
  let : MeasurableSpace Ω := m
  have hz' : Measurable (fun ω => (D ω).input) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ => hz.measurable)
  have hl' : Measurable (fun ω => (D ω).lower) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ => hl.measurable)
  have hr' : Measurable (fun ω => (D ω).upper) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ => hr.measurable)
  exact (hz'.prodMk (hl'.prodMk hr')).subtype_mk

end InterlacingDiffusions.Reflection
