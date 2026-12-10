module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Measure-theoretic part of the Y-only change of law in Theorem 2.19,
arXiv:1607.07182v3. These are actual weighted joint laws; they assert neither
filtration-relative Brownian properties nor consistency across time horizons. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace InterlacingDiffusions

/-- Reweighting by a function of an observed variable commutes with its law. -/
theorem map_withDensity_observable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (f : Ω → A) (w : A → ℝ≥0∞)
    (hf : Measurable f) (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hf, ← lintegral_indicator (hf hs)]
  apply lintegral_congr
  intro ω
  by_cases h : f ω ∈ s <;> simp [h, Function.comp_def]

/-- Under independence, a weight on Y changes only the Y factor of the joint law. -/
theorem independent_tilt_joint_law {Ω A C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → A) (Y : Ω → C) (w : C → ℝ≥0∞)
    (hB : Measurable B) (hY : Measurable Y) (hw : Measurable w)
    (hind : IndepFun B Y P) :
    (P.withDensity (w ∘ Y)).map (fun ω => (B ω, Y ω)) =
      (P.map B).prod ((P.map Y).withDensity w) := by
  have h := map_withDensity_observable P (fun ω => (B ω, Y ω))
    (fun z : A × C => w z.2) (hB.prodMk hY) (hw.comp measurable_snd)
  change (P.withDensity (w ∘ Y)).map (fun ω => (B ω, Y ω)) = _ at h
  rw [h, hind.map_prod_eq_prod_map_map hB.aemeasurable hY.aemeasurable,
    prod_withDensity_right hw]

/-- A unit-integral observable weight gives an actual probability measure. -/
theorem isProbabilityMeasure_observable_tilt {Ω C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C] (P : Measure Ω)
    (Y : Ω → C) (w : C → ℝ≥0∞) (hY : Measurable Y) (hw : Measurable w)
    (hmass : ∫⁻ y, w y ∂P.map Y = 1) :
    IsProbabilityMeasure (P.withDensity (w ∘ Y)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_map hw hY] at hmass
  exact hmass

/-- Unit Y-only reweighting preserves the independent B marginal. -/
theorem independent_tilt_first_law {Ω A C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → A) (Y : Ω → C) (w : C → ℝ≥0∞)
    (hB : Measurable B) (hY : Measurable Y) (hw : Measurable w)
    (hind : IndepFun B Y P) (hmass : ∫⁻ y, w y ∂P.map Y = 1) :
    (P.withDensity (w ∘ Y)).map B = P.map B := by
  have h := congrArg (Measure.map Prod.fst)
    (independent_tilt_joint_law P B Y w hB hY hw hind)
  rw [Measure.map_map measurable_fst (hB.prodMk hY), Measure.map_fst_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass, one_smul] at h
  exact h

/-- The two variables remain independent under unit Y-only reweighting. -/
theorem independent_tilt_indepFun {Ω A C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → A) (Y : Ω → C) (w : C → ℝ≥0∞)
    (hB : Measurable B) (hY : Measurable Y) (hw : Measurable w)
    (hind : IndepFun B Y P) (hmass : ∫⁻ y, w y ∂P.map Y = 1) :
    IndepFun B Y (P.withDensity (w ∘ Y)) := by
  have := isProbabilityMeasure_observable_tilt P Y w hY hw hmass
  apply (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hY.aemeasurable).mpr
  rw [independent_tilt_first_law P B Y w hB hY hw hind hmass,
    map_withDensity_observable P Y w hY hw]
  exact independent_tilt_joint_law P B Y w hB hY hw hind

end InterlacingDiffusions
