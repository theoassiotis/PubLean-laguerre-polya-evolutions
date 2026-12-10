module

public import GLNSpde.Finite.MatrixGLSpectralChartLinear

/-! The first derivative of the actual simple ordered Hermitian eigenvalue.
The proof differentiates the genuine characteristic-root identity and uses
the checked singular-diagonal adjugate formula. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The ordered spectral coordinate of an already decreasing real diagonal
matrix is the displayed coordinate, including multiplicities. -/
theorem spectralChartEigenvalue_real_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (i : Fin n) :
    spectralChartEigenvalue i (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ))) = x i := by
  let A : OV.MatrixModel.Hermitian n :=
    ⟨Matrix.diagonal (fun j => (x j : ℂ)), by simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]⟩
  let tx : OV.Tuple n := ⟨x,hx⟩
  have hm (t : OV.Tuple n) : (OV.Orbital.rootPolynomial t).map (algebraMap ℝ ℂ) =
      ∏ j, (Polynomial.X - Polynomial.C (t.x j : ℂ)) := by
    simp [OV.Orbital.rootPolynomial, Polynomial.map_prod]
  have he : OV.Orbital.rootPolynomial (OV.MatrixModel.eigenvalues A) = OV.Orbital.rootPolynomial tx := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [hm, hm, ← OV.MatrixModel.charpoly_eq A]
    exact Matrix.charpoly_diagonal _
  have hv := congrFun (congrArg OV.Tuple.x (OV.Orbital.rootPolynomial_injective n he)) i
  rw [spectralChartEigenvalue_coordinates _ A.property]
  exact hv



theorem contDiffAt_spectralChartEigenvalue_real_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (i : Fin n) :
    ContDiffAt ℝ ∞ (spectralChartEigenvalue i)
      (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ))) := by
  apply contDiffAt_spectralChartEigenvalue_of_simple
  simpa only [spectralChartEigenvalue_real_diagonal x hx] using hs

/-- Exact first directional derivative of the i-th simple Hermitian
spectral coordinate at a diagonal matrix. -/
theorem spectralChartEigenvalue_gradient_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (i : Fin n)
    (V : ComplexMatrix n) (hV : V.IsHermitian) :
    fderiv ℝ (spectralChartEigenvalue i)
      (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ))) (coordinatesOfMatrix V) = (V i i).re := by
  let z := coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ))
  let E := spectralChartEigenvalue i
  let D := fderiv ℝ E z
  have hE : HasFDerivAt E D z :=
    ((contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i).differentiableAt (by simp)).hasFDerivAt
  have hp := (hasFDerivAt_spectralChartEquation (z,E z)).comp z
    ((hasFDerivAt_id z).prodMk hE)
  have hz : (fun w => spectralChartEquation (w,E w)) = (fun _ : MatrixDriver n → ℝ => (0 : ℝ)) := by
    funext w
    exact spectralChartEquation_eigenvalue w i
  simp only [Function.comp_def, id_eq] at hp
  rw [hz] at hp
  have hd := hp.unique (hasFDerivAt_const (0 : ℝ) z)
  have hv := congrArg (fun L => L (coordinatesOfMatrix V)) hd
  have hdiag : (Matrix.diagonal (fun _ : Fin n => (E z : ℂ)) - spectralChartProjection z) =
      Matrix.diagonal (fun j => ((x i-x j : ℝ) : ℂ)) := by
    dsimp only [E, z]
    rw [spectralChartProjection_coordinates _ (by simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]),
      spectralChartEigenvalue_real_diagonal x hx]
    ext j k
    by_cases hjk : j = k <;> simp [hjk]
  have hdiff : (Matrix.diagonal (fun _ : Fin n => (D (coordinatesOfMatrix V) : ℂ)) -
      spectralChartProjection (coordinatesOfMatrix V)) =
      Matrix.diagonal (fun _ : Fin n => (D (coordinatesOfMatrix V) : ℂ)) - V := by
    rw [spectralChartProjection_coordinates V hV]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
    spectralChartEquationDifferential_apply, hdiag, hdiff,
    spectralChart_detDifferential_characteristic, Matrix.sub_apply, Matrix.diagonal_apply_eq] at hv
  have hh : (D (coordinatesOfMatrix V) - (V i i).re) *
      (∏ j ∈ Finset.univ.erase i, (x i-x j)) = 0 := by
    simpa only [← Complex.ofReal_sub, ← Complex.ofReal_prod, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_im, zero_sub, zero_mul, add_zero] using hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (rootProduct_derivative_ne_zero x hs i))

end GLNSpde
