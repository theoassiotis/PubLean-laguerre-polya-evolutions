import ISDE.Characteristic.LocalResidualBrownianPaths
import ISDE.Characteristic.ResidualDriverGluing

/-! Glue all finite-prefix reciprocal integrals of the enhanced
residuals, apply the countable Lévy characterization, and recover (13). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

/-- The exact stochastic reconstruction uses the same continuous residual
versions for all finite prefixes, one Brownian family and a common past. -/
theorem hasResidualBrownianRepresentation_of_localResiduals
    {η : ℝ} (μ : ProbabilityMeasure (Path OmegaPlus)) (a : OmegaPlus) (ha : IsStrict (particles a))
    (h₀ : ∀ᵐ p ∂μ.toMeasure, p 0 = a)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, IsStrict (particles (p t)))
    (hLocal : ∀ k, HasLocalResidualMartingales η k μ.toMeasure) :
    HasResidualBrownianRepresentation η μ := by
  let P := μ.toMeasure
  obtain ⟨J,hJ,hJe⟩ := exists_augmentedResidualPathVersions (η := η) hStrict
  let L (k : ℕ) : AugmentedResidualLocalization η (k+1) P J :=
    Classical.choice (exists_augmentedResidualLocalization_of_versions (hLocal (k+1)) J hJ hJe)
  let D (k m : ℕ) : LocalResidualBrownianPaths a (L k) m :=
    Classical.choice (exists_localResidualBrownianPaths a ha (L k) m h₀ hStrict)
  let τ (k m : ℕ) := diffusionReconstructionClock a (L k) m
  let σ (k m : ℕ) := stoppedResidualDiffusion a (L k) m
  apply hasResidualBrownianRepresentation_of_inverseWindows μ J hJe τ
    (fun k m => isStoppingTime_diffusionReconstructionClock a (L k) m)
    (fun k p => monotone_diffusionReconstructionClock a (L k) p)
    (fun k => hStrict.mono fun p hp => tendsto_diffusionReconstructionClock a (L k) p hp)
    σ _ D
  refine Eventually.of_forall fun p k m i _ t ht => ?_
  change particleCoordinatePath i.val p (min t (τ k m p)) = (particles (p t)).val i.val
  rw [min_eq_left ht]
  rfl

theorem hasResidualBrownianRepresentation_of_isScalingLimit
    {η : ℝ} (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P)
    (hScale : IsScalingLimit F Q) (a : OmegaPlus) (ha : IsStrict (particles a)) :
    HasResidualBrownianRepresentation η (pointLaw Q a) :=
  hasResidualBrownianRepresentation_of_localResiduals (pointLaw Q a) a ha
    (ae_pointLaw_initial Q a) (ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha)
    (hasLocalResidualMartingales_of_isScalingLimit F Q hScale a ha)

/-- Theorem 4.5 for every admissible strict initial state, with one
independent Brownian family and exact mass at every positive time. -/
theorem theorem4_5_strict_start {η : ℝ} (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus}
    (Q : PathFamily P) (hScale : IsScalingLimit F Q) (a : OmegaPlus) (ha : IsStrict (particles a)) :
    IsISDELaw η (projectedLaw (pointLaw Q a)) ∧
      ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ t > 0, MassIsExact (p t) := by
  have h := ae_exactMass_positive_of_isScalingLimit F Q hScale a ha
  exact ⟨isISDELaw_projected_of_residualBrownianRepresentation (pointLaw Q a)
    (ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha) (h.mono fun _ hp => hp.1)
    (hasResidualBrownianRepresentation_of_isScalingLimit F Q hScale a ha), h.mono fun _ hp => hp.2⟩

 
theorem theorem1_4 : Theorem1_4 :=
  theorem1_4_of_residualBrownianRepresentation (fun _ F _ Q =>
    hasResidualBrownianRepresentation_of_isScalingLimit F Q)

end ISDE
