module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryOccupation
public import InterlacingDiffusions.Stochastic.ScalarDiscountedLifetimeMeasure
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Time integration of genuine killed marginals agrees with the actual
positive-discount path occupation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The test integral of the actual occupation measure is the time integral
of the test of the strict-survival marginal. -/
theorem integral_scalarDiscountedLifetimeMeasure_eq_timeIntegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Measurable (uncurry Y)) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) {rate : ℝ} (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    (∫ z, f z ∂scalarDiscountedLifetimeMeasure P Y τ rate) =
      ∫ t, (∫ z, f z ∂Measure.map (Y t.toNNReal)
        (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω}))
        ∂scalarResolventTimeMeasure rate := by
  let ρ := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite hRate
  let S : Set (ℝ × Ω) := {q | (q.1.toNNReal : WithTop ℝ≥0) < τ q.2}
  let U : ℝ × Ω → ℝ := fun q => Y q.1.toNNReal q.2
  let V : ℝ × Ω → ℝ := S.indicator (fun q => f (U q))
  have hU : Measurable U :=
    hY.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet S := measurableSet_lt
    ((WithTop.measurable_coe.comp measurable_real_toNNReal).comp measurable_fst)
    (hτ.comp measurable_snd)
  have hV : Measurable V := (f.continuous.measurable.comp hU).indicator hS
  have hi : Integrable V (ρ.prod P) := by
    refine (MemLp.of_bound hV.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun q => ?_) : MemLp V 1 (ρ.prod P)).integrable le_rfl
    by_cases hq : q ∈ S
    · simpa only [V, indicator_of_mem hq] using f.norm_coe_le_norm (U q)
    · simp only [V, indicator_of_notMem hq, norm_zero, norm_nonneg]
  change (∫ z, f z ∂Measure.map U ((ρ.prod P).restrict S)) = _
  rw [integral_map hU.aemeasurable f.continuous.aestronglyMeasurable, ← integral_indicator hS]
  change (∫ q, V q ∂ρ.prod P) = _
  rw [integral_prod V hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    have hX : Measurable (Y t.toNNReal) := hY.comp measurable_prodMk_left
    have hSt : MeasurableSet {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω} :=
      measurableSet_lt measurable_const hτ
    rw [integral_map hX.aemeasurable f.continuous.aestronglyMeasurable, ← integral_indicator hSt]
    congr 1

/-- Remove the time density in a Bochner integral against the positive
discount measure. -/
theorem integral_scalarResolventTimeMeasure {rate : ℝ} {g : ℝ → ℝ} :
    (∫ t, g t ∂scalarResolventTimeMeasure rate) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-rate * t) * g t := by
  rw [scalarResolventTimeMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- A killed marginal of mass at most one inherits the bounded-test bound
uniformly in the time and starting point used to define it. -/
theorem norm_integral_boundedContinuous_le_of_mass_le_one
    (μ : Measure ℝ) (hμ : μ univ ≤ 1) (f : ℝ →ᵇ ℝ) :
    ‖∫ y, f y ∂μ‖ ≤ ‖f‖ := by
  have hM : μ univ < ⊤ := hμ.trans_lt ENNReal.one_lt_top
  let : IsFiniteMeasure μ := ⟨hM⟩
  have hn := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f‖)
    (Eventually.of_forall f.norm_coe_le_norm)
  have hm : μ.real univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hμ
  exact hn.trans (mul_le_of_le_one_right (norm_nonneg _) hm)

namespace ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The actual common compact path occupation is the time integral of the
genuine uncapped killed marginal. -/
theorem discountOccupation_eq_timeIntegral
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    (hI : Icc l u ⊆ I) {rate : ℝ} (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    (∫ ω, F.discountOccupation rate f ω ∂P) =
      ∫ t, (∫ z, f z ∂F.killedLaw t.toNNReal) ∂scalarResolventTimeMeasure rate := by
  have hτ : Measurable F.exitTime :=
    F.exitTime_isStoppingTime.measurable.mono F.exitTime_isStoppingTime.measurableSpace_le le_rfl
  obtain ⟨Y, hYm, hYX, _, hTest⟩ := exists_scalarDiscountedLifetimeMeasure F.path
    (fun t => (F.path_adapted t).mono (ℱ.le t)) (F.path_continuous R hlx hxu hI)
    F.exitTime hτ rate hRate
  change (∫ ω, scalarDiscountOccupation (fun t => F.path t ω) (F.exitTime ω) rate f ∂P) = _
  rw [← hTest f, integral_scalarDiscountedLifetimeMeasure_eq_timeIntegral P hYm hτ hRate f]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    have hK : Measure.map (Y t.toNNReal)
        (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < F.exitTime ω}) =
          F.killedLaw t.toNNReal :=
      Measure.map_congr (ae_restrict_of_ae (hYX.mono fun _ hω => hω t.toNNReal))
    rw [hK]

end ScalarCompactHorizonFamily
end InterlacingDiffusions.Stochastic
