import ISDE.Characteristic.CoherentResidualMartingales
import ISDE.Characteristic.MixedResidualInverseWindows
import ISDE.Characteristic.ResidualDriverGluing
import ISDE.Characteristic.EquilibriumProjectedMass

/-! The strict mixed initial law argument for Theorem 1.9 follows the
same reciprocal integration and Lévy proof as the point laws. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

theorem hasResidualBrownianRepresentation_of_exhaustingLocalResiduals
    {η : ℝ} (μ : ProbabilityMeasure (Path OmegaPlus))
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, IsStrict (particles (p t)))
    (hLocal : ∀ K, HasExhaustingLocalResidualMartingales η K μ.toMeasure) :
    HasResidualBrownianRepresentation η μ := by
  let P := μ.toMeasure
  obtain ⟨J,hJ,hJe⟩ := exists_augmentedResidualPathVersions (η := η) hStrict
  have hChoose (k : ℕ) : Nonempty (AugmentedResidualClocks η (k+1) P J) := by
    obtain ⟨R,_,hMono,hInf,_,hM,hV⟩ := hLocal (k+1)
    obtain ⟨L,_⟩ := exists_augmentedResidualClocks_of_versions R hMono hInf hM hV J hJ hJe
    exact ⟨L⟩
  let L (k : ℕ) := Classical.choice (hChoose k)
  let τ (k m : ℕ) := mixedResidualInverseClock (L k) m
  let σ (k m : ℕ) := mixedResidualInverseDiffusion (L k) m
  have hτ (k m : ℕ) := isStoppingTime_mixedResidualInverseClock (L k) m
  have hMono (k : ℕ) (p : Path OmegaPlus) := monotone_mixedResidualInverseClock (L k) p
  have hEx (k : ℕ) : ∀ᵐ p ∂P, Tendsto (fun m => τ k m p) atTop atTop :=
    hStrict.mono fun p hp => tendsto_mixedResidualInverseClock (L k) p hp
  have hσ : ∀ᵐ p ∂P, ∀ k m (i : Fin (k+1)), 0 < τ k m p →
      ∀ t ≤ τ k m p, σ k m i t p = (particles (p t)).val i.val :=
    ae_all_iff.mpr fun k => (ae_mixedResidualInverseDiffusion_eq_on_prefix (L k) hStrict).mono
      fun p hp m i hpos t ht => hp m i t hpos ht
  exact hasResidualBrownianRepresentation_of_inverseWindows μ J hJe τ hτ hMono hEx σ hσ
    (fun k m => Classical.choice (exists_mixedResidualInverseWindow (L k) m hStrict))

/-- The weak ISDE for the particle projection holds for every enhanced
initial law supported on the strict positive chamber. -/
theorem isISDELaw_projected_pathLaw_of_ae_strict_start {η : ℝ}
    (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P)
    (hScale : IsScalingLimit F Q) (m : ProbabilityMeasure OmegaPlus)
    (hm : ∀ᵐ a ∂m.toMeasure, IsStrict (particles a)) :
    IsISDELaw η (projectedLaw (pathLaw Q m)) := by
  have h := ae_strict_surplusZero_pathLaw_of_ae_strict_start F Q hScale m hm
  have hStrict := h.mono fun _ hp => hp.1
  have hMass := h.mono fun _ hp => hp.2.1
  exact isISDELaw_projected_of_residualBrownianRepresentation (pathLaw Q m) hStrict hMass
    (hasResidualBrownianRepresentation_of_exhaustingLocalResiduals (pathLaw Q m) hStrict
      (hasExhaustingLocalResidualMartingales_of_coherentScaling F Q hScale m hm))

/-- Theorem 1.9 with exactly the equilibrium identification still to be
supplied. The random-initial weak ISDE is already discharged. -/
theorem theorem1_9_of_bessel_identification
    (hBessel : ∀ (η : ℝ) (hη : -1 < η) (M : BesselEquilibrium η),
      inverseLaguerreBoundaryHalfGramEquilibrium η hη = M.enhanced) :
    Theorem1_9 := by
  intro η hη F P Q hF hScale M m hm
  have he := inverseBessel_projected_marginals_of_bessel_identification hBessel hη F hF Q hScale M m hm
  exact ⟨he.1, isISDELaw_projected_pathLaw_of_ae_strict_start F Q hScale m
    (ae_strict_lift_of_inverseBessel M m hm), he.2⟩

end ISDE
