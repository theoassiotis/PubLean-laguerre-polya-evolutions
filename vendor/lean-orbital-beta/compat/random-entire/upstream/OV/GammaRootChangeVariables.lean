module

public import OV.GammaRootChart
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Checked change of variables for the actual Gamma/root substitution -/

@[expose] public section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.Orbital

theorem abs_det_gammaRootDerivative {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    |(gammaRootDerivative y.x r).det| = r (Fin.last N) ^ N *
      |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| / |(Matrix.vandermonde y.x).det| := by
  unfold gammaRootDerivative
  have hx : Function.Injective (fun i : Fin N => r i.castSucc) :=
    (gammaRootTuple_strictInterlaces y r hr).strictAnti.injective
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    abs_det_gammaRootJacobianMatrix y.x hy.injective _ hx,
    abs_of_pos hr.1]

/-- No density theorem is assumed: this is the measure-theoretic substitution
with its proved inverse, derivative, image and exact Jacobian. -/
theorem lintegral_gammaRootMap {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j}, g u =
      ∫⁻ r in GammaRootDomain y,
        ENNReal.ofReal (r (Fin.last N) ^ N *
          |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
            |(Matrix.vandermonde y.x).det|) * g (gammaRootMap y.x r) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ)))
    (isOpen_gammaRootDomain y).measurableSet
    (fun r _ => (hasFDerivAt_gammaRootMap y.x r).hasFDerivWithinAt)
    (gammaRootMap_injOn y hy) g
  rw [gammaRootMap_image y hy] at he
  rw [he]
  apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
  intro r hr
  dsimp only
  rw [abs_det_gammaRootDerivative y hy r hr]

end OV.Orbital
