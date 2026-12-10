module

public import GLNSpde.Finite.MatrixGLSpectralChartLineHessian

/-! Actual diagonal spectral derivatives fitting the exact finite Itô
contract, with the spectral-gap Hessian proved from the eigenpair equation. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The genuine Fréchet Hessian of the actual simple ordered Hermitian
eigenvalue has exactly the finite Itô contraction used in source (4). -/
theorem spectralChartEigenvalue_hessian_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (i : Fin n)
    (V : ComplexMatrix n) (hV : V.IsHermitian) :
    fderiv ℝ (fderiv ℝ (spectralChartEigenvalue i))
        (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ)))
        (coordinatesOfMatrix V) (coordinatesOfMatrix V) =
      2 * ∑ j ∈ Finset.univ.erase i, (V i j * V j i).re / (x i-x j) := by
  let z := coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ))
  let v := coordinatesOfMatrix V
  have hb := contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i
  have hl : ContDiffAt ℝ ∞ (fun t : ℝ => spectralChartEigenvalue i (z + t • v)) 0 := by
    have hb' : ContDiffAt ℝ ∞ (spectralChartEigenvalue i) (z + (0:ℝ) • v) := by
      simpa using hb
    exact hb'.comp 0 (contDiff_spectralChartLine x V).contDiffAt
  have hc : deriv (deriv (spectralChartLineEigenvalue x V i)) 0 =
      (fderiv ℝ (fderiv ℝ (spectralChartEigenvalue i)) z v v : ℂ) := by
    change deriv (deriv (fun t : ℝ => (spectralChartEigenvalue i (z + t • v) : ℂ))) 0 = _
    rw [spectralChart_second_deriv_ofReal _ 0 hl, spectralChart_line_second_deriv _ z v hb]
  have hh := congrArg Complex.re (spectralChartLineEigenvalue_second_deriv x hx hs V hV i)
  rw [hc] at hh
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, Complex.re_sum, ← Complex.ofReal_sub, Complex.div_ofReal_re] using hh

/-- Full exact diagonal perturbation contract for the actual globally
ordered spectral coordinate. All analytical derivative fields are proved. -/
theorem spectralChartEigenvalue_derivativesAt {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (i : Fin n) :
    GLSpectralDerivativesAt (spectralChartEigenvalue i) x i
      (fderiv ℝ (spectralChartEigenvalue i)
        (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ))))
      (fderiv ℝ (fderiv ℝ (spectralChartEigenvalue i))
        (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ)))) := by
  have hc := contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i
  exact {
    simple := hs
    value := spectralChartEigenvalue_real_diagonal x hx i
    first := (hc.differentiableAt (by simp)).hasFDerivAt
    second := ((hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    gradient := spectralChartEigenvalue_gradient_diagonal x hx hs i
    hessian := spectralChartEigenvalue_hessian_diagonal x hx hs i }

end GLNSpde
