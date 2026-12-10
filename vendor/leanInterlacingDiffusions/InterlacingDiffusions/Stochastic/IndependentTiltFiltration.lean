module

public import InterlacingDiffusions.Stochastic.IndependentTiltBrownian
public import Mathlib.Probability.Process.Adapted

/-! Common natural-input filtration for the noise under an independent
Y-only tilt. This uses the actual natural filtration, not an assumed
increment-independence field. Finite-horizon density consistency is separate. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace InterlacingDiffusions.Stochastic

/-- The joint natural past is contained in the sigma-algebra of the whole
Brownian past and the full autonomous path. -/
theorem joint_natural_past_le {Ω C : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [TopologicalSpace.MetrizableSpace C] [MeasurableSpace C] [BorelSpace C]
    (B : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → C)
    (hm : ∀ t, StronglyMeasurable (fun ω => (B t ω, Y t ω))) (s : ℝ≥0) :
    Filtration.natural (fun t ω => (B t ω, Y t ω)) hm s ≤
      MeasurableSpace.comap (fun ω => ((fun u : Set.Iic s => B u ω), (fun t => Y t ω)))
        inferInstance := by
  rw [Filtration.natural_eq_comap]
  apply MeasurableSpace.comap_le_comap_of_eq_comp
    (fun z : (Set.Iic s → ℝ) × (ℝ≥0 → C) => fun u : Set.Iic s => (z.1 u, z.2 u))
  · apply Measurable.of_eval
    intro u
    exact ((measurable_pi_apply u).comp measurable_fst).prodMk
      ((measurable_pi_apply (u : ℝ≥0)).comp measurable_snd)
  · rfl

/-- Brownian increments are independent of the actual joint natural past
when the whole noise path is independent of the autonomous path. -/
theorem brownian_increment_indep_natural {Ω C : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [TopologicalSpace.MetrizableSpace C] [MeasurableSpace C] [BorelSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → C)
    (hm : ∀ t, StronglyMeasurable (fun ω => (B t ω, Y t ω)))
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B P)
    (hYm : Measurable (fun ω t => Y t ω))
    (hind : IndepFun (fun ω t => B t ω) (fun ω t => Y t ω) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (Filtration.natural (fun r ω => (B r ω, Y r ω)) hm s) P := by
  have h := brownian_increment_indep_joint_past P B (fun ω r => Y r ω)
    hBm hB hYm hind s t hst
  exact indep_of_indep_of_le_right h (joint_natural_past_le B Y hm s)

/-- Actual Brownian and common natural-filtration input contracts survive a
unit weight on the autonomous path. This does not identify the weighted Y law
with a particular h-transform or assert consistency across horizons. -/
theorem independent_tilt_natural_brownian_contract {Ω C : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [TopologicalSpace.MetrizableSpace C]
    [MeasurableSpace C] [BorelSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → C)
    (hm : ∀ t, StronglyMeasurable (fun ω => (B t ω, Y t ω)))
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B P)
    (hYm : Measurable (fun ω t => Y t ω))
    (hind : IndepFun (fun ω t => B t ω) (fun ω t => Y t ω) P)
    (w : (ℝ≥0 → C) → ℝ≥0∞) (hw : Measurable w)
    (hmass : ∫⁻ y, w y ∂P.map (fun ω t => Y t ω) = 1) :
    IsBrownianReal B (P.withDensity (fun ω => w (fun t => Y t ω))) ∧
      StronglyAdapted (Filtration.natural (fun t ω => (B t ω, Y t ω)) hm) B ∧
      ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
          (Filtration.natural (fun r ω => (B r ω, Y r ω)) hm s)
          (P.withDensity (fun ω => w (fun t => Y t ω))) := by
  have := isProbabilityMeasure_observable_tilt P (fun ω t => Y t ω) w hYm hw hmass
  have hBQ := independent_tilt_isBrownianReal P B _ w hBm hB hYm hw hind hmass
  refine ⟨hBQ, ?_, ?_⟩
  · have h := Filtration.stronglyAdapted_natural hm
    exact fun t => (h t).fst
  · intro s t hst
    exact brownian_increment_indep_natural _ B Y hm hBm hBQ hYm
      (independent_tilt_indepFun P _ _ w hBm hYm hw hind hmass) s t hst

end InterlacingDiffusions.Stochastic
