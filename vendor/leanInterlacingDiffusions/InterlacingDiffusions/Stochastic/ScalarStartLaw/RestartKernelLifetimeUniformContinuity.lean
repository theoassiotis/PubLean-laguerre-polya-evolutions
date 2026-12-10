module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeUniformStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeUniformTimeLaw

/-! Joint positive-time continuity of the actual lifetime transition, uniform
in bounded measurable terminal tests. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The actual killed transition varies continuously with its interior start
and positive elapsed time, uniformly over measurable tests bounded by one. -/
theorem kernel_uniform_test_continuity_startTime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {t : ℝ≥0} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : I × ℝ≥0 in 𝓝 (x,t), ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ y, g y ∂F.kernel R p) - ∫ y, g y ∂F.kernel R (x,t)‖ < ε := by
  have hc : c ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  apply F.kernel_uniform_test_continuity_startTime_of_time R hNull x ht _ ε hε
  intro η hη
  exact F.kernel_uniform_test_continuity_in_time R (fun N _ hN => hNull N hN) hc x ht η hη

/-- Positive-time start and time continuity is uniform also over all
measurable terminal events, in particular over all cumulative thresholds. -/
theorem kernel_uniform_measureReal_continuity_startTime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {t : ℝ≥0} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : I × ℝ≥0 in 𝓝 (x,t), ∀ A : Set ℝ, MeasurableSet A →
      |(F.kernel R p).real A - (F.kernel R (x,t)).real A| < ε := by
  filter_upwards [F.kernel_uniform_test_continuity_startTime R hNull x ht ε hε] with p hp
  intro A hA
  let g : ℝ → ℝ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have hB (y : ℝ) : ‖g y‖ ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [g,hy]
  have h := hp g hg hB
  have hIntegral (q : I × ℝ≥0) : (∫ y, g y ∂F.kernel R q) = (F.kernel R q).real A := by
    rw [show g = A.indicator (fun _ => (1 : ℝ)) by rfl, integral_indicator hA,
      integral_const, smul_eq_mul, mul_one]
    simp only [measureReal_def, Measure.restrict_apply_univ]
  simpa only [hIntegral, Real.norm_eq_abs] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
