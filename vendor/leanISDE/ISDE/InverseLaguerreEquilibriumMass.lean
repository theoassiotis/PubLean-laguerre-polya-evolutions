import ISDE.Characteristic.AllStartsPositiveTimeMass
import ISDE.Finite.ComplexMatrixDufresne
import ISDE.Theorem1_3

/-! Positive-time exact mass and invariance identify the trace of the
physical and native inverse-Laguerre equilibrium laws. -/

open Filter MeasureTheory
open scoped NNReal

namespace ISDE

open ISDE.Finite OV.Ensembles

/-- Equation (121) applied to the invariant enhanced law. -/
theorem ae_exactMass_inverseLaguerreBoundaryHalfGramEquilibrium (η : ℝ) (hη : -1 < η) :
    ∀ᵐ a ∂(inverseLaguerreBoundaryHalfGramEquilibrium η hη).toMeasure, MassIsExact a := by
  let F := canonicalFiniteSystem η
  let m := inverseLaguerreBoundaryHalfGramEquilibrium η hη
  obtain ⟨P, ⟨hF, Q, hScale⟩, _⟩ := theorem1_3 η F
  have hP : P = inverseLaguerreBoundarySemigroup η :=
    semigroup_eq_of_isScalingLimit η
      (fun n => finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric η (n + 1))
      F P hF Q hScale
  have hInv : IsInvariant P m := hP.symm ▸ inverseLaguerreBoundaryHalfGramEquilibrium_isInvariant η hη
  have h := ae_exactMass_timeLaw_of_isScalingLimit_all_starts F Q hScale m 1 (by norm_num)
  rw [timeLaw_eq_lawAfter hF Q] at h
  have hOne : (P.lawAfter m 1).toMeasure = m.toMeasure := hInv 1
  rwa [hOne] at h

/-- The same exact mass property for the native coherent inverse-Wishart
boundary, transported through the checked strictly positive half dilation. -/
theorem ae_exactMass_nativeInverseLaguerrePositiveBoundary (η : ILParameter) :
    ∀ᵐ a ∂(nativeInverseLaguerrePositiveBoundary η).toMeasure, MassIsExact a := by
  have h := ae_exactMass_inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible
  rw [inverseLaguerreBoundaryHalfGramEquilibrium_eq_native_halfDilation] at h
  rw [ProbabilityMeasure.toMeasure_map] at h
  have he := (ae_map_iff (continuous_dilateEnhanced (1 / 2)).measurable.aemeasurable
    measurableSet_massIsExact).mp h
  filter_upwards [he] with a ha
  change mass (dilateParticles (1 / 2) (particles a)) =
    ((1 / 2 : ℝ≥0) * gamma a : ℝ≥0) at ha
  rw [mass_dilateParticles, NNReal.coe_mul] at ha
  exact mul_left_cancel₀ (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) ≠ 0) ha

/-- The static companion input can be consumed at its native scale as a
particle-law statement. The trace assertion is already checked here. -/
theorem nativeInverseWishartBesselIdentification_of_particleLaw {η : ILParameter}
    (h : IsInverseBesselAt 8 η.value (particleLaw (nativeInverseLaguerrePositiveBoundary η))) :
    NativeInverseWishartBesselIdentification η :=
  ⟨h, ae_exactMass_nativeInverseLaguerrePositiveBoundary η⟩

/-- The native particle law alone implies the scale-four correlations
for the physical half-Gram equilibrium. -/
theorem halfGramBoundary_has_scaleFour_correlations_of_nativeParticleLaw {η : ILParameter}
    (h : IsInverseBesselAt 8 η.value (particleLaw (nativeInverseLaguerrePositiveBoundary η))) :
    let μ := inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible
    IsInverseBesselAt 4 η.value (particleLaw μ) ∧ ∀ᵐ a ∂μ.toMeasure, MassIsExact a :=
  halfGramBoundary_has_scaleFour_correlations
    (fun n => complexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (nativeInverseWishartBesselIdentification_of_particleLaw h)

/-- The native factor-eight particle description identifies the corrected
equilibrium after the checked half dilation. -/
theorem halfGramBoundary_eq_besselEquilibrium_of_nativeParticleLaw {η : ILParameter}
    (h : IsInverseBesselAt 8 η.value (particleLaw (nativeInverseLaguerrePositiveBoundary η)))
    (M : BesselEquilibrium η.value) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible = M.enhanced :=
  halfGramBoundary_eq_besselEquilibrium
    (fun n => complexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (nativeInverseWishartBesselIdentification_of_particleLaw h) M

end ISDE
