import ISDE.Finite.DufresneMatrixLaw
import ISDE.Finite.DufresneSpectralStationarity
import ISDE.EquilibriumNormalizationComparison

/-! The isotropic complex specialization of Rider–Valkó's matrix
Dufresne identity, at the physical half-Gram scale of (108) in
arXiv:2408.00717v2. -/

open MeasureTheory
open scoped NNReal

namespace ISDE

/-- The canonical physical half-Gram matrix has the inverse complex Wishart
density. All finite ranks and all admissible parameters are included. -/
theorem complexDufresneInverseLaguerreAt (η : ℝ) (N : ℕ)
    (hN : 0 < N) (hη : -1 < η) :
    ComplexDufresneInverseLaguerreAt η N hN hη :=
  complexDufresneInverseLaguerreAt_of_spectralDensity hN hη
    (finiteMatrixHalfGramEquilibrium_eq_sourceInverseLaguerreNormalized hN hη)

/-- The physical equilibrium is the half dilation of the native
coherent inverse-Wishart boundary law. -/
theorem inverseLaguerreBoundaryHalfGramEquilibrium_eq_native_halfDilation
    (η : OV.Ensembles.ILParameter) :
    inverseLaguerreBoundaryHalfGramEquilibrium η.value η.admissible =
      (nativeInverseLaguerrePositiveBoundary η).map (dilateEnhanced (1 / 2)) :=
  halfGramBoundary_eq_native_halfDilation fun n =>
    complexDufresneInverseLaguerreAt η.value (n+1) (Nat.succ_pos n) η.admissible

end ISDE
