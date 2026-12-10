module

public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitResolvent

/-! Actual scalar diffusion producers on the explicitly constructed Brownian
probability basis. The only analytic inputs are source regularity and the
specified starting point/interior compact interval; Brownian existence is no
longer a premise. These are interior-lifetime and compact killed occupation
conclusions, with no transition-law or endpoint-continuation assertion. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

abbrev ConstructedScalarSample := ConstructedBrownianDriverSpace Unit

abbrev constructedScalarMeasure : Measure ConstructedScalarSample :=
  constructedBrownianDriverMeasure Unit

abbrev constructedScalarBrownian : ℝ≥0 → ConstructedScalarSample → ℝ :=
  constructedBrownianDriver Unit ()

abbrev constructedScalarFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ConstructedScalarSample) :=
  constructedBrownianDriverFiltration Unit

theorem constructedScalarMeasure_probability : IsProbabilityMeasure constructedScalarMeasure :=
  constructedBrownianDriverMeasure_probability Unit

theorem constructedScalarMeasure_complete : constructedScalarMeasure.IsComplete :=
  constructedBrownianDriverMeasure_complete Unit

attribute [local instance] constructedScalarMeasure_probability

theorem constructedScalarBrownian_isBrownianReal :
    IsBrownianReal constructedScalarBrownian constructedScalarMeasure :=
  (constructedBrownianDrivers_contract Unit).1 ()

theorem constructedScalarBrownian_adapted :
    StronglyAdapted constructedScalarFiltration constructedScalarBrownian :=
  (constructedBrownianDrivers_contract Unit).2.1 ()

theorem constructedScalarBrownian_indep_past : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap
      (fun ω => constructedScalarBrownian t ω - constructedScalarBrownian s ω) inferInstance)
    (constructedScalarFiltration s) constructedScalarMeasure :=
  (constructedBrownianDrivers_contract Unit).2.2.1 ()

theorem constructedScalarFiltration_null_initial (N : Set ConstructedScalarSample)
    (hN : constructedScalarMeasure N = 0) : MeasurableSet[constructedScalarFiltration 0] N :=
  (constructedBrownianDrivers_contract Unit).2.2.2.2.2 N hN

/-- An actual consistent source-coefficient interior family on one fixed
explicit probability basis, with no Brownian or filtered-basis premise. -/
theorem exists_constructed_scalar_interior_family_of_regular
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x : ℝ} (hx : x ∈ I) :
    ∃ E : ScalarInteriorExhaustion I x,
      Nonempty (ScalarInteriorFamily constructedScalarMeasure constructedScalarBrownian
        constructedScalarBrownian_isBrownianReal constructedScalarFiltration
        constructedScalarBrownian_adapted constructedScalarBrownian_indep_past a b E) := by
  exact exists_scalar_interior_family_of_regular constructedScalarBrownian_isBrownianReal
    constructedScalarFiltration constructedScalarBrownian_adapted
    constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) R hx

/-- The actual glued scalar path has a strictly positive stopping-time
interior lifetime, is continuous and I-valued before that lifetime, and solves
the original equation throughout every actual compact prefix. -/
theorem exists_constructed_scalar_interior_lifetime_of_regular
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x : ℝ} (hx : x ∈ I) :
    ∃ E : ScalarInteriorExhaustion I x,
    ∃ F : ScalarInteriorFamily constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal constructedScalarFiltration
      constructedScalarBrownian_adapted constructedScalarBrownian_indep_past a b E,
      StronglyAdapted constructedScalarFiltration F.path ∧
      (∀ ω, F.path 0 ω = x) ∧
      IsStoppingTime constructedScalarFiltration F.lifetime ∧
      (∀ ω, (0 : WithTop ℝ≥0) < F.lifetime ω) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) < F.lifetime ω → F.path t ω ∈ I) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) < F.lifetime ω → ContinuousAt (fun s => F.path s ω) t) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ n t, t ≤ F.clock n ω →
        F.path t ω = x + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (F.path r.toNNReal ω)) +
          (F.prefix_data n).integral t ω) := by
  obtain ⟨E, ⟨F⟩⟩ := exists_constructed_scalar_interior_family_of_regular R hx
  exact ⟨E, F, F.path_adapted, F.path_initial, F.lifetime_isStoppingTime,
    F.lifetime_pos, F.path_mem_before_lifetime, F.path_continuousAt_before_lifetime,
    F.original_equation_prefix⟩

/-- One actual compact process on the explicit basis realizes the source
Dirichlet resolvent by its uncapped killed occupation for every positive
discount and every source-continuous forcing. -/
theorem exists_constructed_scalar_uncapped_compact_resolvent_occupation_of_regular
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) :
    ∃ F : ScalarCompactHorizonFamily constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal constructedScalarFiltration
      constructedScalarBrownian_adapted constructedScalarBrownian_indep_past a b l u x,
      StronglyAdapted constructedScalarFiltration F.path ∧ (∀ ω, F.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => F.path t ω) ∧ ∀ t, F.path t ω ∈ Icc l u) ∧
      IsStoppingTime constructedScalarFiltration F.exitTime ∧
      (∀ᵐ ω ∂constructedScalarMeasure, F.exitTime ω = F.physicalExitTime ω) ∧
      ∀ (rate : ℝ) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : ContinuousOn f I),
        Integrable (F.discountOccupation rate f) constructedScalarMeasure ∧
        (∫ ω, F.discountOccupation rate f ω ∂constructedScalarMeasure) =
          R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf x := by
  exact exists_scalar_uncapped_compact_resolvent_occupation_of_regular
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration
    constructedScalarBrownian_adapted constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    R A l x u C hAl hlx hxu huC hI

end InterlacingDiffusions.Stochastic
