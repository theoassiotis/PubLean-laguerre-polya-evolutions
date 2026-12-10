import ISDE.Equilibrium
import ISDE.StateTopology

/-! The Borel mass graph and the enhanced lift of a summable particle law. -/

open Filter Function MeasureTheory Set
open scoped NNReal

namespace ISDE

theorem measurable_mass : Measurable (mass : WPlus → ℝ) :=
  Measurable.tsum fun i => (measurable_pi_apply i).comp measurable_subtype_coe

theorem measurableSet_massIsExact : MeasurableSet {a : OmegaPlus | MassIsExact a} :=
  measurableSet_eq_fun (measurable_mass.comp continuous_particles.measurable)
    (continuous_subtype_val.comp continuous_gamma).measurable

/-- Restricting the projection to the exact mass graph gives a Borel embedding. -/
theorem measurableEmbedding_particles_exactMass :
    MeasurableEmbedding ({a : OmegaPlus | MassIsExact a}.domRestrict particles) := by
  apply ContinuousOn.measurableEmbedding measurableSet_massIsExact continuous_particles.continuousOn
  intro a ha b hb hab
  exact (eq_exactLift_of_massIsExact hab ha).trans (eq_exactLift_of_massIsExact rfl hb).symm

private abbrev projectExactMass := {a : OmegaPlus | MassIsExact a}.domRestrict particles

private theorem range_projectExactMass :
    range projectExactMass = {x : WPlus | Summable x.val} := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact summable_particles a.val
  · intro hx
    have hs : Summable x.val := hx
    let a : OmegaPlus := ⟨(x, ⟨mass x, tsum_nonneg x.property.2⟩),
      (partialSumBound_iff x _).mpr ⟨hs, le_rfl⟩⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

private def zeroEnhanced : OmegaPlus :=
  ⟨(⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩, 0), by intro n; simp⟩

private noncomputable def extendExactMass : WPlus → OmegaPlus :=
  Function.extend projectExactMass Subtype.val (fun _ => zeroEnhanced)

private theorem measurable_extendExactMass : Measurable extendExactMass :=
  measurableEmbedding_particles_exactMass.measurable_extend measurable_subtype_coe measurable_const

private theorem extendExactMass_particles {a : OmegaPlus} (ha : MassIsExact a) :
    extendExactMass (particles a) = a :=
  measurableEmbedding_particles_exactMass.injective.extend_apply _ _
    (⟨a, ha⟩ : {a : OmegaPlus | MassIsExact a})

private theorem isEquilibriumLift_map_extendExactMass {ν : ProbabilityMeasure WPlus}
    (h : ∀ᵐ x ∂ν.toMeasure, Summable x.val) :
    IsEquilibriumLift ν (ν.map extendExactMass) := by
  have hAE : ∀ᵐ x ∂ν.toMeasure, MassIsExact (extendExactMass x) ∧
      particles (extendExactMass x) = x := by
    filter_upwards [h] with x hx
    have hr : x ∈ range projectExactMass := range_projectExactMass.symm ▸ hx
    obtain ⟨a,rfl⟩ := hr
    have hExt : extendExactMass (projectExactMass a) = a.val := extendExactMass_particles a.property
    rw [hExt]
    exact ⟨a.property, rfl⟩
  refine ⟨(ae_map_iff measurable_extendExactMass.aemeasurable measurableSet_massIsExact).mpr
    (hAE.mono fun _ hx => hx.1), ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change (ν.toMeasure.map extendExactMass).map particles = ν.toMeasure
  rw [Measure.map_map continuous_particles.measurable measurable_extendExactMass,
    Measure.map_congr (hAE.mono fun x hx => show (particles ∘ extendExactMass) x = id x from hx.2),
    Measure.map_id]

/-- The particle law determines any enhanced law carried by the exact mass graph. -/
theorem isEquilibriumLift_unique {ν : ProbabilityMeasure WPlus}
    {μ₁ μ₂ : ProbabilityMeasure OmegaPlus}
    (h₁ : IsEquilibriumLift ν μ₁) (h₂ : IsEquilibriumLift ν μ₂) : μ₁ = μ₂ := by
  have h (μ : ProbabilityMeasure OmegaPlus) (hμ : IsEquilibriumLift ν μ) :
      ν.map extendExactMass = μ := by
    rw [← hμ.2]
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.toMeasure.map particles).map extendExactMass = μ.toMeasure
    rw [Measure.map_map measurable_extendExactMass continuous_particles.measurable,
      Measure.map_congr (hμ.1.mono fun a ha =>
        show (extendExactMass ∘ particles) a = id a from extendExactMass_particles ha),
      Measure.map_id]
  exact (h μ₁ h₁).symm.trans (h μ₂ h₂)

/-- The exact enhanced lift exists uniquely precisely for particle laws
supported on summable configurations. -/
theorem existsUnique_isEquilibriumLift_iff (ν : ProbabilityMeasure WPlus) :
    (∃! μ, IsEquilibriumLift ν μ) ↔ ∀ᵐ x ∂ν.toMeasure, Summable x.val := by
  constructor
  · rintro ⟨μ, hμ, -⟩
    rw [← hμ.2]
    have hSet : MeasurableSet {x : WPlus | Summable x.val} := by
      rw [← range_projectExactMass]
      exact measurableEmbedding_particles_exactMass.measurableSet_range
    exact (ae_map_iff continuous_particles.measurable.aemeasurable hSet).mpr
      (Eventually.of_forall summable_particles)
  · intro h
    have he := isEquilibriumLift_map_extendExactMass h
    exact ⟨_, he, fun _ hμ => isEquilibriumLift_unique hμ he⟩

end ISDE
