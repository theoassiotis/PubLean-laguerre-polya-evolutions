import InverseWishart.InfiniteParticles
import InverseWishart.LaguerreHardEdge
import InverseWishart.BesselDiagonalMass
import Batteries.Tactic.OpenPrivate

/-! The native inverse-Bessel correlations force infinitely many positive
particles. This is the exact variance and divergent-mean argument of the
inverse-Wishart companion, applied directly to a determinantal spectrum. -/

open MeasureTheory

open private inverseBesselKernel_symm_of_hardEdge
  inverseBesselKernel_diag_nonneg_of_hardEdge unbounded_inverseBessel_weighted_mean
  from InverseWishart.InfiniteParticles

namespace ISDE

/-- The checked Bessel diagonal divergence rules out every finite positive
particle count. No matrix-law or recovery premise is required. -/
theorem ae_nativeInverseBessel_alphaPlus_pos {η : ℝ} (hη : -1 < η)
    {m : ProbabilityMeasure InverseWishart.Omega}
    (h : InverseWishart.HasDeterminantalPositiveSpectrum m
      (InverseWishart.inverseBesselKernel η)) :
    ∀ᵐ ω ∂m.toMeasure, ∀ i, 0 < InverseWishart.alphaPlus ω i := by
  exact InverseWishart.ae_alphaPlus_pos_of_unbounded_mean h
    (inverseBesselKernel_symm_of_hardEdge InverseWishart.laguerreHardEdgeLimit η hη)
    (inverseBesselKernel_diag_nonneg_of_hardEdge InverseWishart.laguerreHardEdgeLimit η hη)
    (unbounded_inverseBessel_weighted_mean hη InverseWishart.besselDiagonalMassDiverges
      InverseWishart.laguerreHardEdgeLimit h)

end ISDE
