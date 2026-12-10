module

public import InterlacingDiffusions.Stochastic.InteriorLifetimeResolventDensity
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeLaw
public import InterlacingDiffusions.Stochastic.ConstructedScalarDiffusion

/-! Recovery of the time-Laplace integral of the actual killed marginals from
the discounted lifetime measure, with independence of the probability basis. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Stochastic

/-- Fubini on each Borel target gives the actual time-Laplace integral of
the strict-survival scalar marginals. -/
theorem scalarDiscountedLifetimeMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hY : Measurable (uncurry Y)) {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ)
    {A : Set ℝ} (hA : MeasurableSet A) (rate : ℝ) :
    scalarDiscountedLifetimeMeasure P Y τ rate A =
      ∫⁻ t, Measure.map (Y t.toNNReal)
        (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω}) A
        ∂scalarResolventTimeMeasure rate := by
  let U : ℝ × Ω → ℝ := fun q => Y q.1.toNNReal q.2
  let S : Set (ℝ × Ω) := {q | (q.1.toNNReal : WithTop ℝ≥0) < τ q.2}
  have hU : Measurable U :=
    hY.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet S := measurableSet_lt
    ((WithTop.measurable_coe.comp measurable_real_toNNReal).comp measurable_fst)
    (hτ.comp measurable_snd)
  change Measure.map U (((scalarResolventTimeMeasure rate).prod P).restrict S) A = _
  rw [Measure.map_apply hU hA, Measure.restrict_apply (hU hA),
    Measure.prod_apply ((hU hA).inter hS)]
  apply lintegral_congr
  intro t
  have hm : Measurable (Y t.toNNReal) := hY.comp measurable_prodMk_left
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  rfl

namespace ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Evaluation on a Borel set of the actual glued scalar path's discounted
killed occupation. -/
theorem lifetime_resolvent_apply {A : Set ℝ} (hA : MeasurableSet A) (rate : ℝ) :
    scalarDiscountedLifetimeMeasure P F.path F.lifetime rate A =
      ∫⁻ t, F.killedLaw t.toNNReal A ∂scalarResolventTimeMeasure rate :=
  scalarDiscountedLifetimeMeasure_apply P (Y := F.path) F.path_joint_measurable
    F.lifetime_isStoppingTime.measurable' hA rate

end ScalarInteriorFamily

variable {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

attribute [local instance] constructedScalarMeasure_probability

/-- One actual open-interval scalar diffusion and its Lebesgue-density
resolvent, with the Brownian basis supplied by the checked construction. -/
theorem exists_constructed_scalar_killed_lifetime_resolvent_density_of_regular
    (R : ScalarDiffusionRegularOn a b I) (hx : x ∈ I) :
    ∃ E : ScalarInteriorExhaustion I x,
    ∃ F : ScalarInteriorFamily constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal constructedScalarFiltration
      constructedScalarBrownian_adapted constructedScalarBrownian_indep_past a b E,
      ∀ rate : ℝ, 0 < rate →
        ∃ d : ℝ → ℝ, Measurable d ∧ Integrable d volume ∧ (∀ y, 0 ≤ d y) ∧
          scalarDiscountedLifetimeMeasure constructedScalarMeasure F.path F.lifetime rate =
            volume.withDensity (fun y => ENNReal.ofReal (d y)) := by
  obtain ⟨E,⟨F⟩⟩ := exists_constructed_scalar_interior_family_of_regular R hx
  exact ⟨E,F,fun _ hr => F.exists_lifetime_resolvent_density R
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) hr⟩

end InterlacingDiffusions.Stochastic
