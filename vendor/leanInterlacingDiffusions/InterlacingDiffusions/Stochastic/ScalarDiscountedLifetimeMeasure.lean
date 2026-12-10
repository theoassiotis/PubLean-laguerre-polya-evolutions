module

public import InterlacingDiffusions.Analysis.ScalarPathResolvent
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitIntegrals
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFubini
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic

/-! A genuine finite measure for the killed discounted scalar occupation.
A jointly measurable continuous modification is built from the actual
process, then time and sample integration are justified by Fubini. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped NNReal ENNReal BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic

/-- The discounted path-law pushforward restricted to strict survival. -/
def scalarDiscountedLifetimeMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (rate : ℝ) : Measure ℝ :=
  Measure.map (fun q : ℝ × Ω => Y q.1.toNNReal q.2)
    (((scalarResolventTimeMeasure rate).prod P).restrict
      {q : ℝ × Ω | (q.1.toNNReal : WithTop ℝ≥0) < τ q.2})

theorem scalarDiscountedLifetimeMeasure_isFinite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {rate : ℝ} (hRate : 0 < rate) :
    IsFiniteMeasure (scalarDiscountedLifetimeMeasure P Y τ rate) := by
  let : IsFiniteMeasure (scalarResolventTimeMeasure rate) := scalarResolventTimeMeasure_isFinite hRate
  unfold scalarDiscountedLifetimeMeasure
  infer_instance

/-- The same measurable version supplies all bounded continuous test
integrals of the actual discounted killed occupation. -/
theorem exists_scalarDiscountedLifetimeMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, StronglyMeasurable (X t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (rate : ℝ) (hRate : 0 < rate) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      Measurable (uncurry Y) ∧ (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
      IsFiniteMeasure (scalarDiscountedLifetimeMeasure P Y τ rate) ∧
      ∀ f : ℝ →ᵇ ℝ, (∫ z, f z ∂scalarDiscountedLifetimeMeasure P Y τ rate) =
        ∫ ω, scalarDiscountOccupation (fun t => X t ω) (τ ω) rate f ∂P := by
  classical
  obtain ⟨Y,_,hYm,hYX⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification X hX hc
  refine ⟨Y,hYm.measurable,hYX,scalarDiscountedLifetimeMeasure_isFinite P Y τ hRate,?_⟩
  intro f
  let ρ := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite hRate
  let E : Set (ℝ × Ω) := {q | (q.1.toNNReal : WithTop ℝ≥0) < τ q.2}
  let U : ℝ × Ω → ℝ := fun q => Y q.1.toNNReal q.2
  let V : ℝ × Ω → ℝ := E.indicator (fun q => f (U q))
  have hU : Measurable U :=
    hYm.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hE : MeasurableSet E := measurableSet_lt
    ((WithTop.measurable_coe.comp measurable_real_toNNReal).comp measurable_fst) (hτ.comp measurable_snd)
  have hV : Measurable V := (f.continuous.measurable.comp hU).indicator hE
  have hi : Integrable V (ρ.prod P) := by
    refine (MemLp.of_bound hV.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun q => ?_) : MemLp V 1 (ρ.prod P)).integrable le_rfl
    by_cases hq : q ∈ E
    · simpa only [V, indicator_of_mem hq] using f.norm_coe_le_norm (U q)
    · simp only [V, indicator_of_notMem hq, norm_zero, norm_nonneg]
  change (∫ z, f z ∂Measure.map U ((ρ.prod P).restrict E)) = _
  rw [integral_map hU.aemeasurable f.continuous.aestronglyMeasurable, ← integral_indicator hE]
  change (∫ q, V q ∂ρ.prod P) = _
  rw [integral_prod_symm V hi]
  apply integral_congr_ae
  filter_upwards [hYX] with ω hω
  rw [scalarDiscountOccupation_eq_strict, show ρ = scalarResolventTimeMeasure rate from rfl,
    scalarResolventTimeMeasure, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change (ENNReal.ofReal (Real.exp (-rate*t))).toReal • V (t,ω) =
      if (t.toNNReal : WithTop ℝ≥0) < τ ω then Real.exp (-rate*t) * f (X t.toNNReal ω) else 0
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    by_cases h : (t.toNNReal : WithTop ℝ≥0) < τ ω
    · have he : (t,ω) ∈ E := h
      simp only [V, indicator_of_mem he, U, hω, ite_eq_left h]
    · have he : (t,ω) ∉ E := h
      simp only [V, indicator_of_notMem he, mul_zero, ite_eq_right h]

end InterlacingDiffusions.Stochastic
