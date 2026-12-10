module
public import InterlacingDiffusions.Reflection.OneWall
public import InterlacingDiffusions.Reflection.CompactSkorokhodMap
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! Adaptedness of the actual one-wall running-maximum reflection.
The actual frozen-prefix endpoint is 2-Lipschitz by the checked deterministic
lowerRegulator_stability theorem. Only past point evaluations are used to
obtain its measurability at each filtration level. Upper reflection uses the
actual sign-conjugate construction. No probability completion, initial
compatibility, wall separation, or supplied solution is assumed. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
namespace InterlacingDiffusions.Reflection

set_option backward.isDefEq.respectTransparency false

/-- Actual endpoint regulator of the frozen compact input and wall paths. -/
def compactLowerRegulatorEndpoint (T : ℝ≥0)
    (d : C(CompactTime T, ℝ) × C(CompactTime T, ℝ)) : ℝ :=
  lowerRegulator (compactExtend d.1) (compactExtend d.2) T

theorem lipschitzWith_compactLowerRegulatorEndpoint (T : ℝ≥0) :
    LipschitzWith 2 (compactLowerRegulatorEndpoint T) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro d e
  have hz (s : ℝ≥0) (_hs : s ≤ T) :
      |compactExtend d.1 s - compactExtend e.1 s| ≤ dist d e := by
    change |d.1 ((compactClamp T) s) - e.1 ((compactClamp T) s)| ≤ dist d e
    have h0 : dist (d.1 ((compactClamp T) s)) (e.1 ((compactClamp T) s)) ≤ dist d e :=
      (ContinuousMap.dist_apply_le_dist (f := d.1) (g := e.1) ((compactClamp T) s)).trans
        (le_max_left _ _)
    simpa only [Real.dist_eq] using h0
  have hl (s : ℝ≥0) (_hs : s ≤ T) :
      |compactExtend d.2 s - compactExtend e.2 s| ≤ dist d e := by
    change |d.2 ((compactClamp T) s) - e.2 ((compactClamp T) s)| ≤ dist d e
    have h0 : dist (d.2 ((compactClamp T) s)) (e.2 ((compactClamp T) s)) ≤ dist d e :=
      (ContinuousMap.dist_apply_le_dist (f := d.2) (g := e.2) ((compactClamp T) s)).trans
        (le_max_right _ _)
    simpa only [Real.dist_eq] using h0
  have h := lowerRegulator_stability (compactExtend d.1) (compactExtend d.2)
    (compactExtend e.1) (compactExtend e.2) T dist_nonneg dist_nonneg hz hl
  rw [Real.dist_eq]
  change |lowerRegulator (compactExtend d.1) (compactExtend d.2) T -
    lowerRegulator (compactExtend e.1) (compactExtend e.2) T| ≤ (2 : ℝ) * dist d e
  calc
    _ ≤ dist d e + dist d e := h
    _ = _ := by ring

theorem continuous_compactLowerRegulatorEndpoint (T : ℝ≥0) :
    Continuous (compactLowerRegulatorEndpoint T) :=
  (lipschitzWith_compactLowerRegulatorEndpoint T).continuous

theorem measurable_compactLowerRegulatorEndpoint (T : ℝ≥0) :
    Measurable (compactLowerRegulatorEndpoint T) :=
  (continuous_compactLowerRegulatorEndpoint T).measurable

/-- Frozen compact restrictions have exactly the original regulator endpoint. -/
theorem compactLowerRegulatorEndpoint_restrict (z l : C(ℝ≥0, ℝ)) (T : ℝ≥0) :
    compactLowerRegulatorEndpoint T (compactRestrict T z, compactRestrict T l) =
      lowerRegulator z l T := by
  apply lowerRegulator_nonanticipative
  · intro s hs
    change z (min s T) = z s
    rw [min_eq_left hs]
  · intro s hs
    change l (min s T) = l s
    rw [min_eq_left hs]

/-- A compact prefix is measurable at its endpoint from point adaptedness alone.
This makes no assertion that the whole future path is measurable at that time. -/
theorem measurable_compactRestrict_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t)) (T : ℝ≥0) :
    Measurable[ℱ T] (fun ω => compactRestrict T (Z ω)) := by
  let : MeasurableSpace Ω := ℱ T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact hZ.measurable_le s.property.2

theorem adapted_lowerRegulator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z L : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hL : Adapted ℱ (fun t ω => L ω t)) :
    Adapted ℱ (fun t ω => lowerRegulator (Z ω) (L ω) t) := by
  intro T
  have hpair := (measurable_compactRestrict_of_adapted ℱ Z hZ T).prodMk
    (measurable_compactRestrict_of_adapted ℱ L hL T)
  have hm := (measurable_compactLowerRegulatorEndpoint T).comp hpair
  simpa only [Function.comp_def, compactLowerRegulatorEndpoint_restrict] using hm

theorem stronglyAdapted_lowerRegulator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z L : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hL : Adapted ℱ (fun t ω => L ω t)) :
    StronglyAdapted ℱ (fun t ω => lowerRegulator (Z ω) (L ω) t) :=
  (adapted_lowerRegulator ℱ Z L hZ hL).stronglyAdapted

theorem adapted_lowerPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z L : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hL : Adapted ℱ (fun t ω => L ω t)) :
    Adapted ℱ (fun t ω => lowerPath (Z ω) (L ω) t) := by
  intro t
  simpa only [lowerPath] using (hZ t).fun_add (adapted_lowerRegulator ℱ Z L hZ hL t)

theorem stronglyAdapted_lowerPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z L : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hL : Adapted ℱ (fun t ω => L ω t)) :
    StronglyAdapted ℱ (fun t ω => lowerPath (Z ω) (L ω) t) :=
  (adapted_lowerPath ℱ Z L hZ hL).stronglyAdapted

theorem adapted_upperRegulator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z U : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hU : Adapted ℱ (fun t ω => U ω t)) :
    Adapted ℱ (fun t ω => upperRegulator (Z ω) (U ω) t) := by
  have hZ' : Adapted ℱ (fun t ω => (-Z ω) t) := by
    intro t
    simpa only [ContinuousMap.neg_apply] using (hZ t).fun_neg
  have hU' : Adapted ℱ (fun t ω => (-U ω) t) := by
    intro t
    simpa only [ContinuousMap.neg_apply] using (hU t).fun_neg
  simpa only [upperRegulator] using
    adapted_lowerRegulator ℱ (fun ω => -Z ω) (fun ω => -U ω) hZ' hU'

theorem stronglyAdapted_upperRegulator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z U : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hU : Adapted ℱ (fun t ω => U ω t)) :
    StronglyAdapted ℱ (fun t ω => upperRegulator (Z ω) (U ω) t) :=
  (adapted_upperRegulator ℱ Z U hZ hU).stronglyAdapted

theorem adapted_upperPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z U : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hU : Adapted ℱ (fun t ω => U ω t)) :
    Adapted ℱ (fun t ω => upperPath (Z ω) (U ω) t) := by
  intro t
  simpa only [upperPath, upperCorrection, sub_eq_add_neg] using
    (hZ t).fun_sub (adapted_upperRegulator ℱ Z U hZ hU t)

theorem stronglyAdapted_upperPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z U : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hU : Adapted ℱ (fun t ω => U ω t)) :
    StronglyAdapted ℱ (fun t ω => upperPath (Z ω) (U ω) t) :=
  (adapted_upperPath ℱ Z U hZ hU).stronglyAdapted

theorem oneWall_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z L U : Ω → C(ℝ≥0, ℝ))
    (hZ : Adapted ℱ (fun t ω => Z ω t))
    (hL : Adapted ℱ (fun t ω => L ω t))
    (hU : Adapted ℱ (fun t ω => U ω t)) :
    StronglyAdapted ℱ (fun t ω => lowerRegulator (Z ω) (L ω) t) ∧
      StronglyAdapted ℱ (fun t ω => lowerPath (Z ω) (L ω) t) ∧
      StronglyAdapted ℱ (fun t ω => upperRegulator (Z ω) (U ω) t) ∧
      StronglyAdapted ℱ (fun t ω => upperPath (Z ω) (U ω) t) :=
  ⟨stronglyAdapted_lowerRegulator ℱ Z L hZ hL, stronglyAdapted_lowerPath ℱ Z L hZ hL,
    stronglyAdapted_upperRegulator ℱ Z U hZ hU, stronglyAdapted_upperPath ℱ Z U hZ hU⟩

end InterlacingDiffusions.Reflection
