import ISDE.InverseWishartRecoveryComparison
import ISDE.Characteristic.MixedResidualBrownianDrivers

/-! The physical inverse-Bessel equilibrium in Definitions 1.5 and 1.6,
and the resulting Theorems 1.7 and 1.9 of arXiv:2408.00717v2. -/

open MeasureTheory
open scoped ProbabilityTheory

namespace ISDE

open ISDE.Finite



theorem inverseLaguerreBoundaryHalfGramEquilibrium_isInverseBessel
    (η : ℝ) (hη : -1 < η) :
    IsInverseBessel η (particleLaw (inverseLaguerreBoundaryHalfGramEquilibrium η hη)) := by
  let v : OV.Ensembles.ILParameter := ⟨η, hη⟩
  exact (isInverseBesselAt_four_iff _ _).mp
    (halfGramBoundary_has_scaleFour_correlations_of_nativeParticleLaw
      (nativeInverseWishartBoundary_isInverseBesselAt_eight v)).1

/-- The ordered and enhanced equilibrium laws specified in Definitions 1.5
and 1.6, for every parameter in the equilibrium range. -/
noncomputable def inverseBesselEquilibrium (η : ℝ) (hη : -1 < η) : BesselEquilibrium η := by
  let μ := inverseLaguerreBoundaryHalfGramEquilibrium η hη
  have hLaw := inverseLaguerreBoundaryHalfGramEquilibrium_isInverseBessel η hη
  have hLift : IsEquilibriumLift (particleLaw μ) μ :=
    ⟨ae_exactMass_inverseLaguerreBoundaryHalfGramEquilibrium η hη, rfl⟩
  exact {
    inverseBessel := particleLaw μ
    enhanced := μ
    inverseBessel_spec := hLaw
    inverseBessel_unique := fun _ h => eq_of_isInverseBessel hη h hLaw
    enhanced_spec := hLift
    enhanced_unique := fun _ h => isEquilibriumLift_unique h hLift
  }

theorem besselEquilibriumExists : BesselEquilibriumExists :=
  fun η hη => ⟨inverseBesselEquilibrium η hη⟩

/-- The enhanced inverse-Bessel law is the unique probability with the
finite equilibrium corners in Proposition 3.16. -/
theorem proposition3_16 (η : ℝ) (hη : -1 < η) :
    ∃! μ : ProbabilityMeasure OmegaPlus, ∀ n : ℕ,
      positiveBoundaryLink n ∘ₘ μ.toMeasure =
        (finiteMatrixHalfGramEquilibrium η (n+1) (Nat.succ_pos n) hη).toMeasure := by
  refine ⟨(inverseBesselEquilibrium η hη).enhanced,
    inverseLaguerreBoundaryHalfGramEquilibrium_link η hη, ?_⟩
  intro μ hμ
  let B := positiveOrbitalProbabilityBoundary
  apply B.identify.injective
  apply Subtype.ext
  funext n
  apply ProbabilityMeasure.toMeasure_injective
  rw [B.identify_apply, B.identify_apply]
  exact (hμ n).trans (inverseLaguerreBoundaryHalfGramEquilibrium_link η hη n).symm

theorem inverseLaguerreBoundaryHalfGramEquilibrium_eq_besselEquilibrium
    (η : ℝ) (hη : -1 < η) (M : BesselEquilibrium η) :
    inverseLaguerreBoundaryHalfGramEquilibrium η hη = M.enhanced :=
  halfGramBoundary_eq_besselEquilibrium_of_nativeParticleLaw
    (nativeInverseWishartBoundary_isInverseBesselAt_eight (⟨η, hη⟩ : OV.Ensembles.ILParameter)) M

theorem theorem1_7 : Theorem1_7 :=
  theorem1_7_of_bessel_identification inverseLaguerreBoundaryHalfGramEquilibrium_eq_besselEquilibrium

theorem theorem1_9 : Theorem1_9 :=
  theorem1_9_of_bessel_identification inverseLaguerreBoundaryHalfGramEquilibrium_eq_besselEquilibrium

end ISDE
