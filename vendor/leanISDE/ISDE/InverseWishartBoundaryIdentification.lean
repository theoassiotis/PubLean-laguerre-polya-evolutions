import ISDE.InverseWishartBoundaryFactorialTests
import ISDE.InverseWishartFactorialMeasures
import ISDE.InverseWishartFactorialTransport
import ISDE.InverseWishartInfiniteSpectrum
import ISDE.InverseLaguerreEquilibriumMass
import InverseWishart.MainReduction

/-! The native inverse-Bessel description of the coherent ISDE boundary
law. The factor-eight scale is the companion normalization in Theorem 1.6
of arXiv:1901.03117v3. -/

open Filter MeasureTheory Set

namespace ISDE

theorem nativeInverseWishartBoundary_factorialMeasure (η : OV.Ensembles.ILParameter) (r : ℕ) :
    InverseWishart.factorialMeasure r (nativeInverseWishartBoundaryCoordinates η).toMeasure =
      InverseWishart.inverseBesselCorrelationMeasure η.value r :=
  inverseWishartFactorialMeasure_eq_inverseBessel_of_compactTests η.value η.admissible
    (nativeInverseWishartBoundaryCoordinates η) r
    (fun _ hφ hs => nativeInverseWishartBoundary_factorialTest η hφ hs)

theorem nativeInverseWishartBoundary_hasDeterminantalPositiveSpectrum
    (η : OV.Ensembles.ILParameter) :
    InverseWishart.HasDeterminantalPositiveSpectrum (nativeInverseWishartBoundaryCoordinates η)
      (InverseWishart.inverseBesselKernel η.value) :=
  hasDeterminantalPositiveSpectrum_of_compactTests η.value η.admissible
    (nativeInverseWishartBoundaryCoordinates η)
    (fun _ _ hφ hs => nativeInverseWishartBoundary_factorialTest η hφ hs)

theorem nativeInverseWishartBoundary_ae_mem_omegaPlusZero (η : OV.Ensembles.ILParameter) :
    ∀ᵐ ω ∂(nativeInverseWishartBoundaryCoordinates η).toMeasure, ω ∈ InverseWishart.omegaPlusZero := by
  let μ := nativeInverseLaguerrePositiveBoundary η
  have hp := ae_nativeInverseBessel_alphaPlus_pos η.admissible
    (nativeInverseWishartBoundary_hasDeterminantalPositiveSpectrum η)
  have hSet : MeasurableSet {ω : InverseWishart.Omega | ∀ i, 0 < InverseWishart.alphaPlus ω i} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_lt measurable_const ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)))
  have hpMap : ∀ᵐ ω ∂μ.toMeasure.map inverseWishartPositiveState,
      ω ∈ {ω : InverseWishart.Omega | ∀ i, 0 < InverseWishart.alphaPlus ω i} := by
    simpa only [μ, nativeInverseWishartBoundaryCoordinates, ProbabilityMeasure.toMeasure_map,
      mem_setOf_eq] using hp
  have hpSource := (ae_map_iff measurable_inverseWishartPositiveState.aemeasurable hSet).mp hpMap
  change ∀ᵐ ω ∂μ.toMeasure.map inverseWishartPositiveState, ω ∈ InverseWishart.omegaPlusZero
  refine (ae_map_iff measurable_inverseWishartPositiveState.aemeasurable
    InverseWishart.measurableSet_omegaPlusZero).mpr ?_
  filter_upwards [hpSource, ae_exactMass_nativeInverseLaguerrePositiveBoundary η] with a ha hm
  exact inverseWishartPositiveState_mem_omegaPlusZero hm ha

theorem inverseWishartParticleLaw_nativeInverseWishartBoundaryCoordinates
    (η : OV.Ensembles.ILParameter) :
    inverseWishartParticleLaw (nativeInverseWishartBoundaryCoordinates η) =
      particleLaw (nativeInverseLaguerrePositiveBoundary η) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [inverseWishartParticleLaw, nativeInverseWishartBoundaryCoordinates, particleLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_inverseWishartOrderedRow measurable_inverseWishartPositiveState]
  rfl

/-- The native coherent ISDE boundary projects to the exact ordered
inverse-Bessel law of scale eight. -/
theorem nativeInverseWishartBoundary_isInverseBesselAt_eight (η : OV.Ensembles.ILParameter) :
    IsInverseBesselAt 8 η.value (particleLaw (nativeInverseLaguerrePositiveBoundary η)) := by
  rw [← inverseWishartParticleLaw_nativeInverseWishartBoundaryCoordinates η]
  exact isInverseBesselAt_eight_inverseWishartParticleLaw η.value η.admissible
    (nativeInverseWishartBoundaryCoordinates η) (nativeInverseWishartBoundary_ae_mem_omegaPlusZero η)
    (nativeInverseWishartBoundary_hasDeterminantalPositiveSpectrum η).1
    (nativeInverseWishartBoundary_factorialMeasure η)

theorem nativeInverseWishartBesselIdentification (η : OV.Ensembles.ILParameter) :
    NativeInverseWishartBesselIdentification η :=
  nativeInverseWishartBesselIdentification_of_particleLaw (nativeInverseWishartBoundary_isInverseBesselAt_eight η)

end ISDE
