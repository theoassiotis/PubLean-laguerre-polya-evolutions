module
public import CauchyMoments.CayleyMatrix
public import Mathlib.Topology.Instances.Matrix

/-!
# Topology of the actual Cayley chart

Continuity of nonsingular matrix inversion proves that the literal Cayley
transform is a homeomorphism, hence a measurable equivalence, from actual
Hermitian matrices to unitaries with invertible I+U.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

theorem continuous_hermitianCayleyMatrix (N : ℕ) : Continuous (@hermitianCayleyMatrix N) := by
  have hD : Continuous (fun H : HermitianMatrix N =>
      Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)+(H:Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_const.add continuous_subtype_val
  have hInv : Continuous (fun H : HermitianMatrix N =>
      (Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)+(H:Matrix (Fin N) (Fin N) ℂ))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro H
    apply (continuousAt_matrix_inv _ ?_).comp hD.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cayleyDenominator H)))
  exact (continuous_const.sub continuous_subtype_val).mul hInv

theorem continuous_hermitianCayley (N : ℕ) : Continuous (@hermitianCayley N) :=
  (continuous_hermitianCayleyMatrix N).subtype_mk _

theorem continuous_hermitianCayleyChart (N : ℕ) : Continuous (@hermitianCayleyChart N) :=
  (continuous_hermitianCayley N).subtype_mk _

theorem continuous_unitaryInverseCayley (N : ℕ) : Continuous (@unitaryInverseCayley N) := by
  have hU : Continuous (fun U : CayleyUnitaryChart N => (U.val:Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hD : Continuous (fun U : CayleyUnitaryChart N =>
      1+(U.val:Matrix (Fin N) (Fin N) ℂ)) := continuous_const.add hU
  have hInv : Continuous (fun U : CayleyUnitaryChart N =>
      (1+(U.val:Matrix (Fin N) (Fin N) ℂ))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro U
    apply (continuousAt_matrix_inv _ ?_).comp hD.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp U.property))
  apply Continuous.subtype_mk
  change Continuous (fun U : CayleyUnitaryChart N =>
    Complex.I • ((1-(U.val:Matrix (Fin N) (Fin N) ℂ))*(1+(U.val:Matrix (Fin N) (Fin N) ℂ))⁻¹))
  exact (continuous_const : Continuous (fun _ : CayleyUnitaryChart N => Complex.I)).smul
    ((continuous_const.sub hU).mul hInv)

@[expose] def cayleyHomeomorph (N : ℕ) : HermitianMatrix N ≃ₜ CayleyUnitaryChart N where
  toEquiv := cayleyEquiv N
  continuous_toFun := continuous_hermitianCayleyChart N
  continuous_invFun := continuous_unitaryInverseCayley N

@[expose] def cayleyMeasurableEquiv (N : ℕ) : HermitianMatrix N ≃ᵐ CayleyUnitaryChart N :=
  (cayleyHomeomorph N).toMeasurableEquiv

end CauchyMoments
end
