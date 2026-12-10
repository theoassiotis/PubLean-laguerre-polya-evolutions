import ISDE.Characteristic.LocalResidualInverseDrivers
import ISDE.Probability.StoppedReciprocalDriverPaths

/-! Continuous reciprocal-integral driver paths on each common finite
localization, with the exact dyadic recovery of the stopped residual. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

/-- Normalized stopped noise for the deterministic-start windows. -/
abbrev LocalResidualBrownianPaths {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ) :=
  StoppedReciprocalDriverPaths μ (augmentedPathFiltration μ) (stoppedResidualIntegrator a L m)
    (stoppedResidualDiffusion a L m) (diffusionReconstructionClock a L m)

theorem exists_localResidualBrownianPaths {η : ℝ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (ha : IsStrict (particles a))
    (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (h₀ : ∀ᵐ p ∂μ, p 0 = a) (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    Nonempty (LocalResidualBrownianPaths a L m) := by
  let M := stoppedResidualIntegrator a L m
  let σ := stoppedResidualDiffusion a L m
  let τ := diffusionReconstructionClock a L m
  let ε := (diffusionStopFloor a k m).toNNReal
  let C := (L.R (2^m)).toNNReal
  have hε : 0 < diffusionStopFloor a k m := diffusionStopFloor_pos a ha k m
  have hε' : 0 < ε := Real.toNNReal_pos.mpr hε
  obtain ⟨hM,hM₂,hComp⟩ := stoppedResidualIntegrator_data a L m hStrict
  have hσ := stoppedResidualDiffusion_data a L m h₀ hStrict
  have hM₀ (i : Fin (k+1)) : M i 0 =ᵐ[μ] 0 := by
    filter_upwards [L.ae_agreement] with p hp
    simp [M,stoppedResidualIntegrator, hp.1 i.val 0]
  have hMc (i : Fin (k+1)) : ∀ᵐ p ∂μ, Continuous (fun t => M i t p) :=
    Eventually.of_forall fun p => (J i.val p).continuous.comp (continuous_id.min continuous_const)
  exact exists_stoppedReciprocalDriverPaths μ pathFiltration M σ τ
    (isStoppingTime_diffusionReconstructionClock a L m) C ε (diffusionStopCap m) hε'
    (diffusionReconstructionClock_le_cap a L m) hM hM₂ hM₀
    (fun i => Eventually.of_forall fun p t => stoppedResidualIntegrator_stop a L m i t p)
    hMc (fun i => (hσ i).1) (fun i => Eventually.of_forall (hσ i).2.1)
    (fun i => by simpa only [ε, Real.coe_toNNReal _ hε.le] using (hσ i).2.2) hComp

end ISDE
