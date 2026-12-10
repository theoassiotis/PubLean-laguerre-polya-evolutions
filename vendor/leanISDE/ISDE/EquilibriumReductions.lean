import ISDE.Theorem1_3Reduction
import ISDE.Finite.Proposition3_7

/-! The long-time conclusion in Theorem 1.7 and the marginal uniqueness
argument in Theorem 1.9. The half-Gram identification with the named Bessel
law and positive-time exact mass stay explicit in these reductions. -/

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped BoundedContinuousFunction ProbabilityTheory Topology

namespace ISDE

open ISDE.Finite



theorem theorem1_7_of_finite_symmetric_cores_and_bessel_identification
    (hCore : ∀ (η : ℝ) (n : ℕ), IsGeneratorCore
      (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator (finiteSymmetricCoreTests (n+1)))
    (hBessel : ∀ (η : ℝ) (hη : -1 < η) (M : BesselEquilibrium η),
      inverseLaguerreBoundaryHalfGramEquilibrium η hη = M.enhanced) : Theorem1_7 := by
  intro η hη F P Q hF hScale M
  have hP := semigroup_eq_of_isScalingLimit η (hCore η) F P hF Q hScale
  subst P
  refine ⟨?_,?_,?_⟩
  · intro κ
    simp_rw [timeLaw_eq_lawAfter hF Q]
    rw [← hBessel η hη M]
    exact inverseLaguerreBoundarySemigroup_lawAfter_tendsto_halfGramEquilibrium η hη κ
  · rw [← hBessel η hη M]
    exact inverseLaguerreBoundaryHalfGramEquilibrium_isInvariant η hη
  · intro μ hμ
    rw [← hBessel η hη M]
    exact inverseLaguerreBoundaryHalfGramEquilibrium_eq_of_isInvariant η hη μ hμ



theorem theorem1_7_of_bessel_identification
    (hBessel : ∀ (η : ℝ) (hη : -1 < η) (M : BesselEquilibrium η),
      inverseLaguerreBoundaryHalfGramEquilibrium η hη = M.enhanced) : Theorem1_7 :=
  theorem1_7_of_finite_symmetric_cores_and_bessel_identification
    (fun η n => finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric η (n+1)) hBessel

/-- Time marginals of any probability law on continuous paths are weakly continuous. -/
theorem continuous_timeLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] (μ : ProbabilityMeasure (Path E)) :
    Continuous (timeLaw μ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have he (t : Time) : ∫ x, f x ∂(timeLaw μ t).toMeasure = ∫ p, f (p t) ∂μ.toMeasure :=
    integral_map (ContinuousMap.measurable_eval t).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [he]
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun t => (f.continuous.measurable.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun p => f.norm_coe_le_norm (p t)) (integrable_const _)
  exact Eventually.of_forall fun p => f.continuous.comp p.continuous

theorem timeLaw_projectedLaw (μ : ProbabilityMeasure (Path OmegaPlus)) (t : Time) :
    timeLaw (projectedLaw μ) t = particleLaw (timeLaw μ t) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.toMeasure.map projectPath).map (fun p : Path WPlus => p t) =
    (μ.toMeasure.map (fun p : Path OmegaPlus => p t)).map particles
  rw [Measure.map_map (ContinuousMap.measurable_eval t) measurable_projectPath,
    Measure.map_map continuous_particles.measurable (ContinuousMap.measurable_eval t)]
  rfl

/-- Among the initial lifts in Theorem 1.9, the all-times projected marginal
condition is equivalent to the specified equilibrium lift. The forward
implication uses exactness of the enhanced mass at each positive time. -/
theorem inverseBessel_marginal_uniqueness_of_positiveTimeMass {η : ℝ}
    (M : BesselEquilibrium η) {P : MarkovSemigroup OmegaPlus} (hF : IsFeller P) (Q : PathFamily P)
    (m : ProbabilityMeasure OmegaPlus)
    (hMass : ∀ t : Time, 0 < t →
      ∀ᵐ a ∂(timeLaw (pathLaw Q m) t).toMeasure, MassIsExact a)
    (hInv : IsInvariant P M.enhanced) :
    (∀ t : Time, timeLaw (projectedLaw (pathLaw Q m)) t = M.inverseBessel) ↔ m = M.enhanced := by
  constructor
  · intro h
    have hEq (t : Time) (ht : 0 < t) : timeLaw (pathLaw Q m) t = M.enhanced :=
      M.enhanced_unique _ ⟨hMass t ht, (timeLaw_projectedLaw (pathLaw Q m) t).symm.trans (h t)⟩
    let s (n : ℕ) : Time := 1 / ((n : Time)+1)
    have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h₀ := ((continuous_timeLaw (pathLaw Q m)).tendsto (0 : Time)).comp hs
    have h₁ : Tendsto (fun n => timeLaw (pathLaw Q m) (s n)) atTop (𝓝 M.enhanced) := by
      apply tendsto_const_nhds.congr
      intro n
      exact (hEq _ (by dsimp [s]; positivity)).symm
    exact (timeLaw_zero_of_pathLaw Q m).symm.trans (tendsto_nhds_unique h₀ h₁)
  · rintro rfl t
    rw [timeLaw_projectedLaw, timeLaw_eq_lawAfter hF Q]
    have ht : P.lawAfter M.enhanced t = M.enhanced := ProbabilityMeasure.toMeasure_injective (hInv t)
    rw [ht]
    exact M.enhanced_spec.2

end ISDE
