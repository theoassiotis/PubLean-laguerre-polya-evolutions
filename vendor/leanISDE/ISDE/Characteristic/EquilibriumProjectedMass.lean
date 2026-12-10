import ISDE.Characteristic.ProjectedMassLaws
import ISDE.EquilibriumReductions

/-! The mass premise in the stationary marginal argument is supplied
by §4.2 for initial laws supported on the strict chamber. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ISDE

set_option maxHeartbeats 600000 in
/-- Every mixture of strict initial states is on the exact mass graph
at each strictly positive time. -/
theorem ae_exactMass_timeLaw_of_ae_strict_start {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (m : ProbabilityMeasure OmegaPlus) (hm : ∀ᵐ a ∂m.toMeasure, IsStrict (particles a))
    (t : Time) (ht : 0 < t) :
    ∀ᵐ a ∂(timeLaw (pathLaw Q m) t).toMeasure, MassIsExact a := by
  have hPoint : ∀ᵐ a ∂m.toMeasure, ∀ᵐ p ∂Q.kernel a, MassIsExact (p t) := by
    filter_upwards [hm] with a ha
    exact (ae_exactMass_positive_of_isScalingLimit F Q hScale a ha).mono fun _ hp => hp.2 t ht
  have hMix : ∀ᵐ p ∂(Q.kernel ∘ₘ m.toMeasure), MassIsExact (p t) :=
    Measure.ae_comp_of_ae_ae
      (measurableSet_massIsExact.preimage (ContinuousMap.measurable_eval t)) hPoint
  have hLaw : (pathLaw Q m).toMeasure = Q.kernel ∘ₘ m.toMeasure := rfl
  rw [timeLaw, ProbabilityMeasure.toMeasure_map, hLaw]
  exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable measurableSet_massIsExact).mpr hMix

theorem ae_strict_lift_of_inverseBessel {η : ℝ} (M : BesselEquilibrium η)
    (m : ProbabilityMeasure OmegaPlus) (hm : particleLaw m = M.inverseBessel) :
    ∀ᵐ a ∂m.toMeasure, IsStrict (particles a) := by
  have h : ∀ᵐ x ∂(particleLaw m).toMeasure, IsStrict x := by
    rw [hm]
    exact M.inverseBessel_spec.1.mono fun _ hx => hx.1
  rw [particleLaw, ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map continuous_particles.measurable.aemeasurable h

/-- The initial marginal and stationary-lift equivalence of Theorem 1.9.
Only the equilibrium identification remains a premise here. -/
theorem inverseBessel_projected_marginals_of_bessel_identification
    (hBessel : ∀ (η : ℝ) (hη : -1 < η) (M : BesselEquilibrium η),
      inverseLaguerreBoundaryHalfGramEquilibrium η hη = M.enhanced)
    {η : ℝ} (hη : -1 < η) (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus}
    (hF : IsFeller P) (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (M : BesselEquilibrium η) (m : ProbabilityMeasure OmegaPlus)
    (hm : particleLaw m = M.inverseBessel) :
    let ν := projectedLaw (pathLaw Q m)
    timeLaw ν 0 = M.inverseBessel ∧
      ((∀ t : Time, timeLaw ν t = M.inverseBessel) ↔ m = M.enhanced) := by
  have hInit : timeLaw (projectedLaw (pathLaw Q m)) 0 = M.inverseBessel := by
    rw [timeLaw_projectedLaw, timeLaw_zero_of_pathLaw, hm]
  have hM := theorem1_7_of_bessel_identification hBessel η hη F P Q hF hScale M
  exact ⟨hInit, inverseBessel_marginal_uniqueness_of_positiveTimeMass M hF Q m
    (ae_exactMass_timeLaw_of_ae_strict_start F Q hScale m (ae_strict_lift_of_inverseBessel M m hm))
    hM.2.1⟩

end ISDE
