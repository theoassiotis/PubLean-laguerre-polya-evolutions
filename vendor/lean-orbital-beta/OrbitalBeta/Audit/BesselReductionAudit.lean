module

public import OrbitalBeta.Boundary.BesselReduction
public import OrbitalBeta.Foundations.JointDiagonalProjection



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Audit.BesselReduction
open Draft Foundations
example (hf : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hi : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) : MainResults :=
  mainResults_of_orbitalFourier_and_inversion hf hi
example (hf : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hi : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) : Theorem113 :=
  theorem113_of_orbitalFourier_and_inversion hf hi
example (hf : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hi : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) : Theorem116 :=
  theorem116_of_orbitalFourier_and_inversion hf hi
example (hf : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hi : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) : Theorem36 :=
  theorem36_of_orbitalFourier_and_inversion hf hi
example (hl : ∀ t : PositiveTheta, OrbitalJointLaplaceImaginaryLimit t)
    (hi : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) : MainResults :=
  mainResults_of_orbitalFourier_and_inversion
    (fun t => (orbitalJointFourierLimit_iff_laplaceImaginary t).mpr (hl t)) hi
example (t : PositiveTheta) (a : Draft.Array) (k N : ℕ) (h : k ≤ N) (z : Fin (k+1) → ℝ) :
    finiteJointDiagonalLaplace t N (k+1) (a N) (Nat.succ_le_succ h)
      (fun i => Complex.I*(z i:ℂ)) = orbitalPrefixJointFourier t a k N z :=
  finiteJointDiagonalLaplace_imaginary_eq_orbitalPrefixJointFourier t a k N h z
example (t : PositiveTheta) : OrbitalJointDiagonalLimit t ↔ OrbitalJointLaplaceImaginaryLimit t :=
  orbitalJointDiagonalLimit_iff_laplaceImaginary t

#print axioms OrbitalBeta.jointDiagonalLinearForm
#print axioms OrbitalBeta.jointDiagonalLinearForm_apply
#print axioms OrbitalBeta.jointDiagonalFourier
#print axioms OrbitalBeta.jointDiagonalFourier_eq_integral
#print axioms OrbitalBeta.charFunDual_real_eq_charFun
#print axioms OrbitalBeta.jointDiagonalFourier_finiteDiagonalLaw_pi
#print axioms OrbitalBeta.jointDiagonalLinearForm_coefficients
#print axioms OrbitalBeta.tendsto_jointDiagonalFourier_of_tendsto
#print axioms OrbitalBeta.orbitalPrefixJointFourier
#print axioms OrbitalBeta.orbitalPrefixJointFourier_eq_integral
#print axioms OrbitalBeta.OrbitalJointFourierLimit
#print axioms OrbitalBeta.orbitalJointDiagonalLimit_of_fourier
#print axioms OrbitalBeta.orbitalJointFourierLimit_of_diagonal
#print axioms OrbitalBeta.orbitalJointDiagonalLimit_iff_fourier
#print axioms OrbitalBeta.Foundations.prefixCompletion
#print axioms OrbitalBeta.Foundations.arrayPrefix_prefixCompletion
#print axioms OrbitalBeta.Foundations.arrayPrefix_surjective
#print axioms OrbitalBeta.Foundations.prefixDiagonal_prefixProjection
#print axioms OrbitalBeta.Foundations.prefixDiagonalVector_prefixProjection
#print axioms OrbitalBeta.Foundations.orbitalPrefixAt_eq_map_projection
#print axioms OrbitalBeta.Foundations.finiteJointDiagonalLaplace_imaginary_eq_orbitalPrefixJointFourier
#print axioms OrbitalBeta.OrbitalJointLaplaceImaginaryLimit
#print axioms OrbitalBeta.orbitalJointFourierLimit_iff_laplaceImaginary
#print axioms OrbitalBeta.orbitalJointDiagonalLimit_of_laplaceImaginary
#print axioms OrbitalBeta.orbitalJointDiagonalLimit_iff_laplaceImaginary
#print axioms OrbitalBeta.finiteOrbitalJointDiagonalLaw
#print axioms OrbitalBeta.FiniteOrbitalDiagonalMixingInjective
#print axioms OrbitalBeta.FiniteOrbitalDiagonalTransformInjective
#print axioms OrbitalBeta.finiteOrbitalDiagonalMixingInjective_iff_transform
#print axioms OrbitalBeta.finiteOrbitalJointDiagonalLaw_rowMarginal_eq
#print axioms OrbitalBeta.coherentJointDiagonalInjective_of_finiteOrbitalDiagonalMixingInjective
#print axioms OrbitalBeta.coherentJointDiagonalInjective_of_finiteOrbitalDiagonalTransformInjective
#print axioms OrbitalBeta.boundaryInterfaceOfOrbitalFourierAndInversion
#print axioms OrbitalBeta.mainResults_of_boundaryInterfaces
#print axioms OrbitalBeta.mainResults_of_orbitalFourier_and_inversion
#print axioms OrbitalBeta.theorem113_of_orbitalFourier_and_inversion
#print axioms OrbitalBeta.theorem116_of_orbitalFourier_and_inversion
#print axioms OrbitalBeta.theorem36_of_orbitalFourier_and_inversion

end OrbitalBeta.Audit.BesselReduction
