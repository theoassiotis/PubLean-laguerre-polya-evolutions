import ISDE.InverseWishartBoundaryIdentification
import ISDE.InverseBesselParticleLawUniqueness
import InverseWishart.LaguerreFixedWindow
import Batteries.Tactic.OpenPrivate

/-! Identification with the recovered mixing law in the companion theorem.
On its positive exact-mass support the ordered rows determine all four
Olshanski–Vershik coordinates. -/

open Filter MeasureTheory
open scoped NNReal

open private extendExactMass measurable_extendExactMass extendExactMass_particles
  from ISDE.ExactEquilibriumLift

namespace ISDE

private theorem inverseWishartPositiveState_extendExactMass
    {ω : InverseWishart.Omega} (hω : ω ∈ InverseWishart.omegaPlusZero) :
    inverseWishartPositiveState (extendExactMass (inverseWishartOrderedRow ω)) = ω := by
  obtain ⟨hneg, _, hγ₂, hs, hγ₁⟩ := hω
  let x := inverseWishartOrderedRow ω
  let g : ℝ≥0 := ⟨mass x, tsum_nonneg x.property.2⟩
  let a : OmegaPlus := ⟨(x, g), (partialSumBound_iff x g).mpr ⟨hs, le_rfl⟩⟩
  have ha : MassIsExact a := rfl
  change inverseWishartPositiveState (extendExactMass (particles a)) = ω
  rw [extendExactMass_particles ha]
  have hδ : InverseWishart.delta ω = ∑' i, (InverseWishart.alphaPlus ω i)^2 := by
    simp only [InverseWishart.gamma2, hneg, zero_pow (by decide : (2 : ℕ) ≠ 0),
      tsum_zero, sub_zero] at hγ₂
    exact sub_eq_zero.mp hγ₂
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (funext fun i => (hneg i).symm))
    (Prod.ext hγ₁.symm hδ.symm)

private theorem inverseWishartParticleLaw_map_exactState
    (m : ProbabilityMeasure InverseWishart.Omega)
    (hPlus : ∀ᵐ ω ∂m.toMeasure, ω ∈ InverseWishart.omegaPlusZero) :
    (inverseWishartParticleLaw m).map (inverseWishartPositiveState ∘ extendExactMass) = m := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [inverseWishartParticleLaw, ProbabilityMeasure.toMeasure_map]
  have hAE : ((inverseWishartPositiveState ∘ extendExactMass) ∘ inverseWishartOrderedRow)
      =ᵐ[m.toMeasure] id :=
    hPlus.mono fun _ h => inverseWishartPositiveState_extendExactMass h
  rw [Measure.map_map (measurable_inverseWishartPositiveState.comp measurable_extendExactMass)
    measurable_inverseWishartOrderedRow, Measure.map_congr hAE, Measure.map_id]

/-- The positive exact-mass spectral law with the companion's Borel
factorial correlations is the coherent ISDE law in the same coordinates.
In particular this applies to the actual recovered law of Theorem 1.6. -/
theorem inverseWishartLaw_eq_nativeInverseWishartBoundaryCoordinates
    (η : OV.Ensembles.ILParameter) (m : ProbabilityMeasure InverseWishart.Omega)
    (hPlus : ∀ᵐ ω ∂m.toMeasure, ω ∈ InverseWishart.omegaPlusZero)
    (hFact : ∀ r, InverseWishart.factorialMeasure r m.toMeasure =
      InverseWishart.inverseBesselCorrelationMeasure η.value r) :
    m = nativeInverseWishartBoundaryCoordinates η := by
  let μ := nativeInverseWishartBoundaryCoordinates η
  have hm := isInverseBesselAt_eight_inverseWishartParticleLaw η.value η.admissible m hPlus
    (ae_injOn_positiveInverseWishart_of_rankTwoFactorialMeasure η.value (hFact 2)) hFact
  have hμ := isInverseBesselAt_eight_inverseWishartParticleLaw η.value η.admissible μ
    (nativeInverseWishartBoundary_ae_mem_omegaPlusZero η)
    (nativeInverseWishartBoundary_hasDeterminantalPositiveSpectrum η).1
    (nativeInverseWishartBoundary_factorialMeasure η)
  have hEq := eq_of_isInverseBesselAt (by norm_num : (0 : ℝ) < 8) η.admissible hm hμ
  rw [← inverseWishartParticleLaw_map_exactState m hPlus, hEq,
    inverseWishartParticleLaw_map_exactState μ (nativeInverseWishartBoundary_ae_mem_omegaPlusZero η)]

/-- The matrix recovery map of the companion gives the same boundary
probability as the direct coherent construction used by the ISDE. -/
theorem inverseWishartRecoveredLaw_eq_nativeInverseWishartBoundaryCoordinates
    (η : OV.Ensembles.ILParameter) (hW : InverseWishart.FiniteWeylFormula)
    {M : ProbabilityMeasure InverseWishart.InfiniteHermitian}
    (hM : InverseWishart.IsInverseWishart η.value M) {R : InverseWishart.InfiniteHermitian → InverseWishart.Omega}
    (hR : Measurable R) (hrec : ∀ᵐ A ∂M.toMeasure, InverseWishart.Recovers A (R A)) :
    M.map R = nativeInverseWishartBoundaryCoordinates η := by
  let m := M.map R
  have hmap : M.toMeasure.map R = m.toMeasure := (ProbabilityMeasure.toMeasure_map _).symm
  have h := InverseWishart.inverseWishart_recovered_law hW InverseWishart.laguerreHardEdgeLimit
    InverseWishart.laguerreIntermediateWavefunctionBounds η.admissible hM hR hrec hmap
  apply inverseWishartLaw_eq_nativeInverseWishartBoundaryCoordinates η m
  · exact (ae_iff_measure_eq InverseWishart.measurableSet_omegaPlusZero.nullMeasurableSet).mpr
      (h.1.trans measure_univ.symm)
  · exact InverseWishart.factorialMeasure_eq_inverseBessel_of_hardEdge hW
      InverseWishart.laguerreHardEdgeLimit η.admissible hM hR hrec hmap

end ISDE
