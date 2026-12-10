import ISDE.EquilibriumDensityLimit
import ISDE.Finite.MatrixDufresneReduction
import ISDE.Finite.NativeInverseLaguerreBoundary

/-! The finite and boundary normalizations in Proposition 3.16. The two
external inputs are stated at their own native scales. -/

open Filter MeasureTheory
open scoped NNReal

namespace ISDE

open ISDE.Finite OV.Ensembles

/-- The needed characterization from Assiotis (2019), Theorem 1.6, of
the coherent factor-two inverse-Wishart boundary law. -/
def NativeInverseWishartBesselIdentification (η : ILParameter) : Prop :=
  let μ := nativeInverseLaguerrePositiveBoundary η
  IsInverseBesselAt 8 η.value (particleLaw μ) ∧ ∀ᵐ a ∂μ.toMeasure, MassIsExact a

theorem finiteMatrixHalfGramEquilibrium_eq_nativePositiveRow_half
    {η : ILParameter} {N : ℕ} {hN : 0 < N}
    (hD : ComplexDufresneInverseLaguerreAt η.value N hN η.admissible) :
    finiteMatrixHalfGramEquilibrium η.value N hN η.admissible =
      (nativeInverseLaguerrePositiveRow η N).map (dilateFiniteRow (1 / 2)) := by
  let d : ℝ≥0 := 1 / 2
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe isClosed_orderedNonnegative.measurableSet).map_injective
  change (finiteMatrixHalfGramEquilibrium η.value N hN η.admissible).toMeasure.map Subtype.val =
    ((nativeInverseLaguerrePositiveRow η N).toMeasure.map (dilateFiniteRow d)).map Subtype.val
  have h : (Subtype.val ∘ dilateFiniteRow (N := N) d) =
      (fun x : Fin N → ℝ => (1 / 2 : ℝ) • x) ∘ Subtype.val := by
    funext x i
    change (↑d : ℝ) * x.val i = (1 / 2 : ℝ) * x.val i
    norm_num [d]
  have hm : Measurable (fun x : Fin N → ℝ => (1 / 2 : ℝ) • x) :=
    measurable_const_smul _
  rw [Measure.map_map measurable_subtype_coe (continuous_dilateFiniteRow d).measurable, h,
    ← Measure.map_map hm measurable_subtype_coe, nativeInverseLaguerrePositiveRow_map_val,
    Measure.map_map hm OV.Tuple.measurable_x]
  exact finiteMatrixHalfGramEquilibrium_eq_nativeInverseLaguerreRow_map_half hD

/-- At the level of enhanced boundary laws, the physical finite densities
identify the half-Gram equilibrium as the half dilation of the native law. -/
theorem halfGramBoundary_eq_native_halfDilation {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible =
      (nativeInverseLaguerrePositiveBoundary η).map (dilateEnhanced (1 / 2)) :=
  inverseLaguerreBoundaryHalfGramEquilibrium_eq_dilation_of_finite η.admissible
    (fun n => nativeInverseLaguerrePositiveRow η (n+1)) (1 / 2)
    (fun n => (finiteMatrixHalfGramEquilibrium_eq_nativePositiveRow_half (hD n)).symm)
    (tendsto_nativeInverseLaguerrePositiveRow_embedUnscaled η)

/-- The native factor-eight description gives the corrected scale-four
factorial correlations and exact mass for the physical equilibrium. -/
theorem halfGramBoundary_has_scaleFour_correlations {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (hW : NativeInverseWishartBesselIdentification η) :
    let μ := inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible
    IsInverseBesselAt 4 η.value (particleLaw μ) ∧ ∀ᵐ a ∂μ.toMeasure, MassIsExact a := by
  dsimp only
  rw [halfGramBoundary_eq_native_halfDilation hD]
  have h := isEquilibriumLift_map_dilate
    (ν := particleLaw (nativeInverseLaguerrePositiveBoundary η)) ⟨hW.2, rfl⟩ (1 / 2)
  rw [h.2]
  refine ⟨?_, h.1⟩
  have hScale : (↑(1 / 2 : ℝ≥0) : ℝ) * 8 = 4 := by norm_num
  rw [← hScale]
  exact isInverseBesselAt_map_dilate hW.1 (1 / 2) (by norm_num)

/-- The half dilation of the native factor-eight description is the
corrected inverse-Bessel enhanced equilibrium. -/
theorem nativeInverseLaguerrePositiveBoundary_halfDilation_eq_besselEquilibrium
    {η : ILParameter} (hW : NativeInverseWishartBesselIdentification η)
    (M : BesselEquilibrium η.value) :
    (nativeInverseLaguerrePositiveBoundary η).map (dilateEnhanced (1 / 2)) = M.enhanced := by
  have hLift := isEquilibriumLift_map_dilate
    (ν := particleLaw (nativeInverseLaguerrePositiveBoundary η)) ⟨hW.2, rfl⟩ (1 / 2)
  have hParticles : IsInverseBessel η.value
      ((particleLaw (nativeInverseLaguerrePositiveBoundary η)).map (dilateParticles (1 / 2))) := by
    apply (isInverseBesselAt_four_iff _ _).mp
    have h := isInverseBesselAt_map_dilate hW.1 (1 / 2) (by norm_num)
    norm_num at h
    exact h
  exact M.enhanced_unique _ ⟨hLift.1, hLift.2.trans (M.inverseBessel_unique _ hParticles)⟩

/-- The finite Dufresne identification and the native factor-eight
boundary description give the corrected equilibrium identification. -/
theorem halfGramBoundary_eq_besselEquilibrium {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (hW : NativeInverseWishartBesselIdentification η) (M : BesselEquilibrium η.value) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible = M.enhanced :=
  (halfGramBoundary_eq_native_halfDilation hD).trans
    (nativeInverseLaguerrePositiveBoundary_halfDilation_eq_besselEquilibrium hW M)

/-- Construction of the corrected equilibrium from the native factor-eight
boundary description and uniqueness of its half-dilated particle law. -/
noncomputable def besselEquilibrium_of_native_description {η : ILParameter}
    (hW : NativeInverseWishartBesselIdentification η)
    (hUnique : ∀ ν, IsInverseBessel η.value ν →
      ν = (particleLaw (nativeInverseLaguerrePositiveBoundary η)).map (dilateParticles (1 / 2))) :
    BesselEquilibrium η.value := by
  let μ := (nativeInverseLaguerrePositiveBoundary η).map (dilateEnhanced (1 / 2))
  let ν := (particleLaw (nativeInverseLaguerrePositiveBoundary η)).map (dilateParticles (1 / 2))
  have hLift : IsEquilibriumLift ν μ := isEquilibriumLift_map_dilate ⟨hW.2, rfl⟩ (1 / 2)
  have hParticles : IsInverseBessel η.value ν := by
    apply (isInverseBesselAt_four_iff _ _).mp
    have h := isInverseBesselAt_map_dilate hW.1 (1 / 2) (by norm_num)
    norm_num at h
    exact h
  exact ⟨ν, μ, hParticles, hUnique, hLift,
    fun _ h => isEquilibriumLift_unique h hLift⟩

/-- The physical scale-one equilibrium differs from the native scale-two
law whenever the native particle description holds. -/
theorem halfGramBoundary_ne_native_of_description {η : ILParameter}
    (hD : ∀ n : ℕ, ComplexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible)
    (hW : NativeInverseWishartBesselIdentification η) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible ≠
      nativeInverseLaguerrePositiveBoundary η := by
  rw [halfGramBoundary_eq_native_halfDilation hD]
  intro hEq
  have hLift := isEquilibriumLift_map_dilate
    (ν := particleLaw (nativeInverseLaguerrePositiveBoundary η)) ⟨hW.2, rfl⟩ (1 / 2)
  rw [hEq] at hLift
  exact map_dilateParticles_ne_of_ae_top_pos (by norm_num)
    (hW.1.1.mono fun _ hx => hx.1.2 0) hLift.2.symm

end ISDE
