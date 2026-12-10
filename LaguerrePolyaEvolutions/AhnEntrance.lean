import LaguerrePolyaEvolutions.AhnOrbitalEntrance
import LaguerrePolyaEvolutions.AhnFiniteRankAbsorption
import LaguerrePolyaEvolutions.AhnLogConvergence

/-! The identity-start entrance and existence in Definition 1.3 of
Assiotis–Li, arXiv:2611.08073v1. -/

open GLNSpde GLNSpde.Draft MeasureTheory

namespace LaguerrePolyaEvolutions

/-- All boundary coordinates are positive throughout the strictly positive
time axis, on a single event of full measure. -/
theorem glBoundaryPathFamily_expNegCoordinates_ae_all_coordinates_pos (θ : ℝ) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ expNegCoordinates : Measure (Path UpsilonPlus)),
      ∀ t : Time, 0 < t → ∀ i : ℕ, 0 < (p t).val.1 i :=
  glBoundaryPathFamily_ae_coordinates_pos_of_fixedTime θ expNegCoordinates
    (glBoundaryPathFamily_expNegCoordinates_ae_coordinate_pos θ)

/-- The normalized matrix log paths admit the Ahn ensemble law of
Definition 1.3. -/
theorem ahnEnsembleExists_proved : ahnEnsembleExists :=
  ahnEnsembleExists_of_identityStart_positivity
    (glBoundaryPathFamily_expNegCoordinates_ae_all_coordinates_pos 0)

end LaguerrePolyaEvolutions
