module

public import InterlacingDiffusions.Analysis.ScalarCDFContinuity
public import InterlacingDiffusions.Analysis.ScalarCDFMeasurability
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Actual scalar path resolvent measures. The exponential time average is
a pushforward of the time-path product measure, and its cumulative values are
genuine Laplace transforms of the full marginal laws. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal

namespace InterlacingDiffusions

/-- Positive-time Lebesgue measure with exponential discount. -/
def scalarResolventTimeMeasure (rate : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-rate * t)))

theorem scalarResolventTimeMeasure_isFinite {rate : ℝ} (hRate : 0 < rate) :
    IsFiniteMeasure (scalarResolventTimeMeasure rate) :=
  isFiniteMeasure_withDensity_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hRate) 0).hasFiniteIntegral

/-- Full exponentially discounted law of a scalar path with its original
sample law. The pushforward keeps all absorbing endpoint atoms. -/
def scalarPathResolvent {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (X : ℝ → Ω → E) (rate : ℝ) : Measure E :=
  Measure.map (uncurry X) ((scalarResolventTimeMeasure rate).prod P)

theorem scalarPathResolvent_isFinite {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℝ → Ω → E) {rate : ℝ} (hRate : 0 < rate) :
    IsFiniteMeasure (scalarPathResolvent P X rate) := by
  let : IsFiniteMeasure (scalarResolventTimeMeasure rate) := scalarResolventTimeMeasure_isFinite hRate
  unfold scalarPathResolvent
  infer_instance

/-- A measurable cumulative event has resolvent mass equal to its actual
time-Laplace integral. -/
theorem measureReal_scalarPathResolvent_apply {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] (X : ℝ → Ω → E) (hX : Measurable (uncurry X))
    {A : Set E} (hA : MeasurableSet A) {rate : ℝ} (hRate : 0 < rate) :
    (scalarPathResolvent P X rate).real A =
      ∫ t in Ioi (0 : ℝ), Real.exp (-rate * t) * (Measure.map (X t) P).real A := by
  let E := uncurry X ⁻¹' A
  have hE : MeasurableSet E := hA.preimage hX
  have hXt (t : ℝ) : Measurable (X t) := hX.comp measurable_prodMk_left
  let : IsFiniteMeasure (scalarResolventTimeMeasure rate) := scalarResolventTimeMeasure_isFinite hRate
  rw [measureReal_def, scalarPathResolvent, Measure.map_apply hX hA, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top P _)]
  rw [scalarResolventTimeMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change (ENNReal.ofReal (Real.exp (-rate * t))).toReal • (P (Prod.mk t ⁻¹' E)).toReal =
      Real.exp (-rate * t) * (Measure.map (X t) P).real A
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, measureReal_def,
      Measure.map_apply (hXt t) hA]
    rfl

/-- The actual full probability resolvent has mass (1/\lambda). -/
theorem measureReal_scalarPathResolvent_univ
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℝ → Ω → E) (hX : Measurable (uncurry X))
    {rate : ℝ} (hRate : 0 < rate) :
    (scalarPathResolvent P X rate).real univ = 1 / rate := by
  rw [measureReal_scalarPathResolvent_apply X hX MeasurableSet.univ hRate]
  have hm (s : ℝ) : Measurable (X s) := hX.comp measurable_prodMk_left
  simp only [measureReal_def, Measure.map_apply (hm _) MeasurableSet.univ,
    preimage_univ, measure_univ, ENNReal.toReal_one, mul_one]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hRate)]
  simp

/-- Equality of actual cumulative path resolvents determines positive-time
event masses at null frontiers, including on a compactified state space. -/
theorem event_eq_of_path_resolvents
    {Ω Ωhat E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωhat]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {Phat : Measure Ωhat} [IsProbabilityMeasure Phat]
    (X : ℝ → Ω → E) (Xhat : ℝ → Ωhat → F) (hX : Measurable (uncurry X))
    (hXhat : Measurable (uncurry Xhat)) {A : Set E} {B : Set F}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hR : ∀ n : ℕ,
      (scalarPathResolvent P X ((n : ℝ) + 1)).real A =
        (scalarPathResolvent Phat Xhat ((n : ℝ) + 1)).real B)
    {t : ℝ} (ht : 0 < t)
    (hXt : ∀ᵐ ω ∂P, ContinuousAt (fun s => X s ω) t)
    (hXhatT : ∀ᵐ ω ∂Phat, ContinuousAt (fun s => Xhat s ω) t)
    (hNoFrontier : Measure.map (X t) P (frontier A) = 0)
    (hNoFrontierHat : Measure.map (Xhat t) Phat (frontier B) = 0) :
    Measure.map (X t) P A = Measure.map (Xhat t) Phat B := by
  have hm (s : ℝ) : Measurable (X s) := hX.comp measurable_prodMk_left
  have hmh (s : ℝ) : Measurable (Xhat s) := hXhat.comp measurable_prodMk_left
  refine event_measure_eq_of_cumulative_resolvents
    (fun s => Measure.map (X s) P) (fun s => Measure.map (Xhat s) Phat) A B ?_ ?_
    (measurable_measureReal_map_set_of_jointlyMeasurable X hX hA)
    (measurable_measureReal_map_set_of_jointlyMeasurable Xhat hXhat hB)
    ?_ ht ?_ ?_
  · intro s
    simp [Measure.map_apply (hm s) MeasurableSet.univ]
  · intro s
    simp [Measure.map_apply (hmh s) MeasurableSet.univ]
  · intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    simpa only [measureReal_scalarPathResolvent_apply X hX hA hn,
      measureReal_scalarPathResolvent_apply Xhat hXhat hB hn] using hR n
  · exact (measureReal_map_continuousAt_of_frontier_null hA (fun s => (hm s).aemeasurable)
      hXt hNoFrontier).tendsto.mono_left nhdsWithin_le_nhds
  · exact (measureReal_map_continuousAt_of_frontier_null hB (fun s => (hmh s).aemeasurable)
      hXhatT hNoFrontierHat).tendsto.mono_left nhdsWithin_le_nhds

/-- Equality of the actual cumulative path resolvents implies the positive-time
Siegmund equality at atom-free thresholds. Continuity hypotheses concern the
actual paths at the observed time. -/
theorem siegmund_cumulative_of_path_resolvents
    {Ω Ωhat : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωhat]
    {P : Measure Ω} [IsProbabilityMeasure P] {Phat : Measure Ωhat} [IsProbabilityMeasure Phat]
    (X : ℝ → Ω → ℝ) (Xhat : ℝ → Ωhat → ℝ) (hX : Measurable (uncurry X))
    (hXhat : Measurable (uncurry Xhat)) (x y : ℝ)
    (hR : ∀ n : ℕ,
      (scalarPathResolvent P X ((n : ℝ) + 1)).real (Iic y) =
        (scalarPathResolvent Phat Xhat ((n : ℝ) + 1)).real (Ici x))
    {t : ℝ} (ht : 0 < t)
    (hXt : ∀ᵐ ω ∂P, ContinuousAt (fun s => X s ω) t)
    (hXhatT : ∀ᵐ ω ∂Phat, ContinuousAt (fun s => Xhat s ω) t)
    (hNoAtom : Measure.map (X t) P {y} = 0)
    (hNoAtomHat : Measure.map (Xhat t) Phat {x} = 0) :
    Measure.map (X t) P (Iic y) = Measure.map (Xhat t) Phat (Ici x) := by
  apply event_eq_of_path_resolvents X Xhat hX hXhat measurableSet_Iic measurableSet_Ici
    hR ht hXt hXhatT
  · simpa only [frontier_Iic] using hNoAtom
  · simpa only [frontier_Ici] using hNoAtomHat

end InterlacingDiffusions
