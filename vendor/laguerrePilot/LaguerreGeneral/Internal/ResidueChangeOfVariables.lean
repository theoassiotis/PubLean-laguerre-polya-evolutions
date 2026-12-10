module

public import LaguerreGeneral.Internal.ResidueJacobian
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal
open Set MeasureTheory

namespace LaguerreGeneral.Internal

lemma isOpen_strictInterlacingSet (n : ℕ) (x : Fin (n + 1) → ℝ) :
    IsOpen (strictInterlacingSet n x) := by
  unfold strictInterlacingSet
  simp_rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

/-- The residue chart transports its actual absolute Jacobian density to ordinary
Lebesgue measure on the n-coordinate simplex. This does not yet identify that
Jacobian density with the Dixon–Anderson kernel. -/
lemma residueChart_map_jacobian (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Measure.map (residueChart n x)
      ((volume.restrict (strictInterlacingSet n x)).withDensity
        (fun y => ENNReal.ofReal |(residueJacobianMatrix n x y).det|)) =
      volume.restrict (openWeightSimplex n) := by
  have hdet : ∀ y : Fin n → ℝ, (residueJacobianMatrix n x y).det =
      (fderiv ℝ (residueChart n x) y).toLinearMap.det := by
    intro y
    rw [residueJacobianMatrix_eq_toMatrix, LinearMap.det_toMatrix']
  simp_rw [hdet]
  rw [← (residueChart_bijOn n x hx).image_eq]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    (isOpen_strictInterlacingSet n x).measurableSet.nullMeasurableSet
    (fun y _ => ((differentiable_residueChart n x) y).hasFDerivAt.hasFDerivWithinAt)
    (residueChart_injOn n x hx)

/-- The corresponding nonnegative integral substitution, for arbitrary integrands. -/
lemma residueChart_lintegral_substitution (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ u in openWeightSimplex n, g u =
      ∫⁻ y in strictInterlacingSet n x,
        ENNReal.ofReal |(residueJacobianMatrix n x y).det| * g (residueChart n x y) := by
  have hdet : ∀ y : Fin n → ℝ, (residueJacobianMatrix n x y).det =
      (fderiv ℝ (residueChart n x) y).toLinearMap.det := by
    intro y
    rw [residueJacobianMatrix_eq_toMatrix, LinearMap.det_toMatrix']
  simp_rw [hdet]
  rw [← (residueChart_bijOn n x hx).image_eq]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_strictInterlacingSet n x).measurableSet
    (fun y _ => ((differentiable_residueChart n x) y).hasFDerivAt.hasFDerivWithinAt)
    (residueChart_injOn n x hx) g

end LaguerreGeneral.Internal
