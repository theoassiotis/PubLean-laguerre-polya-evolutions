module

public import InterlacingDiffusions.Analysis.ScalarCDFContinuity
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Actual cumulative probabilities are measurable in time (and threshold)
when the actual scalar path is jointly measurable. Endpoint atoms are included. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace InterlacingDiffusions

/-- Time measurability of the actual full path law on any measurable target. -/
theorem measurable_measureReal_map_set_of_jointlyMeasurable
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} [SFinite P] (X : A → Ω → E)
    (hX : Measurable (Function.uncurry X)) {s : Set E} (hs : MeasurableSet s) :
    Measurable (fun t => (Measure.map (X t) P).real s) := by
  have hXt (t : A) : Measurable (X t) := hX.comp measurable_prodMk_left
  have he : (fun t => (Measure.map (X t) P).real s) =
      (fun t => (P (Prod.mk t ⁻¹' (Function.uncurry X ⁻¹' s))).toReal) := by
    funext t
    rw [measureReal_def,Measure.map_apply (hXt t) hs]
    rfl
  rw [he]
  exact (measurable_measure_prodMk_left (hs.preimage hX)).ennreal_toReal

/-- The actual left-inclusive cumulative law is jointly measurable in time
and terminal threshold; no atom-free or density premise is used. -/
theorem measurable_measureReal_map_Iic_joint
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [SFinite P] (X : A → Ω → ℝ)
    (hX : Measurable (Function.uncurry X)) :
    Measurable (fun q : A × ℝ => (Measure.map (X q.1) P).real (Iic q.2)) := by
  have hXt (t : A) : Measurable (X t) := hX.comp measurable_prodMk_left
  have hE : MeasurableSet {p : (A × ℝ) × Ω | X p.1.1 p.2 ≤ p.1.2} :=
    measurableSet_le (hX.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_fst.snd
  have hh := (measurable_measure_prodMk_left (ν := P) hE).ennreal_toReal
  convert hh using 1
  funext q
  rw [measureReal_def,Measure.map_apply (hXt q.1) measurableSet_Iic]
  rfl

/-- The actual right-inclusive full tail is likewise jointly measurable. -/
theorem measurable_measureReal_map_Ici_joint
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [SFinite P] (X : A → Ω → ℝ)
    (hX : Measurable (Function.uncurry X)) :
    Measurable (fun q : A × ℝ => (Measure.map (X q.1) P).real (Ici q.2)) := by
  have hXt (t : A) : Measurable (X t) := hX.comp measurable_prodMk_left
  have hE : MeasurableSet {p : (A × ℝ) × Ω | p.1.2 ≤ X p.1.1 p.2} :=
    measurableSet_le measurable_fst.snd (hX.comp (measurable_fst.fst.prodMk measurable_snd))
  have hh := (measurable_measure_prodMk_left (ν := P) hE).ennreal_toReal
  convert hh using 1
  funext q
  rw [measureReal_def,Measure.map_apply (hXt q.1) measurableSet_Ici]
  rfl

end InterlacingDiffusions
