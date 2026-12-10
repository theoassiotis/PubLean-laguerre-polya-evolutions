module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The finite componentwise exponentiation change of variables. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace GLNSpde

def coordinatesExp {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (y i)

theorem coordinatesExp_injective {n : ℕ} : Function.Injective (coordinatesExp (n := n)) :=
  fun _ _ h => funext fun i => Real.exp_injective (congrFun h i)

theorem continuous_coordinatesExp {n : ℕ} : Continuous (coordinatesExp (n := n)) :=
  continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i)

/-- The diagonal Fréchet derivative of the simultaneous scalar exponentials. -/
def coordinatesExpDerivative {n : ℕ} (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (Real.exp (y i)) • ContinuousLinearMap.proj i

theorem hasFDerivAt_coordinatesExp {n : ℕ} (y : Fin n → ℝ) :
    HasFDerivAt coordinatesExp (coordinatesExpDerivative y) y := by
  unfold coordinatesExp coordinatesExpDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  have h : HasFDerivAt (fun z : Fin n → ℝ => z i)
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply i y
  exact h.exp

theorem coordinatesExpDerivative_det {n : ℕ} (y : Fin n → ℝ) :
    (coordinatesExpDerivative y).det = Real.exp (∑ i, y i) := by
  classical
  change LinearMap.det (coordinatesExpDerivative y).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' (coordinatesExpDerivative y).toLinearMap =
      Matrix.diagonal fun i => Real.exp (y i) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    simp only [ContinuousLinearMap.coe_coe, coordinatesExpDerivative, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    split <;> simp_all
  rw [hmat, Matrix.det_diagonal, Real.exp_sum]

/-- Componentwise exp transfers the Jacobian-weighted Lebesgue integral on
any measurable region to the literal integral over its image. -/
theorem lintegral_coordinatesExp_image {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ z in coordinatesExp '' S, f z =
      ∫⁻ y in S, ENNReal.ofReal (Real.exp (∑ i, y i)) * f (coordinatesExp y) := by
  simpa only [coordinatesExpDerivative_det, abs_of_pos (Real.exp_pos _)] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun y _ => (hasFDerivAt_coordinatesExp y).hasFDerivWithinAt)
      coordinatesExp_injective.injOn f

end GLNSpde
