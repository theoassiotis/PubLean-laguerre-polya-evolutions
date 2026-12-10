module

public import GLNSpde.Finite.MatrixGLSpectralChartLine

/-! First variation of the concrete normalized eigenvector chart. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual first derivative of the affine Hermitian entry. -/
theorem spectralChart_hasDerivAt_entryLine {n : ℕ} (x : Fin n → ℝ)
    (V : ComplexMatrix n) (j k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Matrix.diagonal (fun k => (x k : ℂ))) j k + (s : ℂ) * V j k)
      (V j k) t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (V j k)).const_add
    ((Matrix.diagonal (fun k => (x k : ℂ))) j k)

/-- First and second derivatives of the normalized chart component vanish. -/
theorem spectralChartLineEigenvector_self_derivatives {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n) (i : Fin n) :
    deriv (spectralChartLineEigenvector x V i i) 0 = 0 ∧
    deriv (deriv (spectralChartLineEigenvector x V i i)) 0 = 0 := by
  have he := spectralChartLineEigenvector_self_eventuallyEq x hx hs V i
  constructor
  · exact he.deriv_eq.trans (deriv_const 0 (1 : ℂ))
  · have hh := he.deriv.deriv_eq
    simpa only [deriv_const'] using hh

/-- Exact first variation of every off-diagonal normalized eigenvector
component, proved by differentiating the genuine eigenpair identity. -/
theorem spectralChartLineEigenvector_deriv_of_ne {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n)
    (hV : V.IsHermitian) (i j : Fin n) (hji : j ≠ i) :
    deriv (spectralChartLineEigenvector x V i j) 0 = V j i / ((x i - x j : ℝ) : ℂ) := by
  classical
  have hu (k : Fin n) :=
    ((contDiffAt_spectralChartLineEigenvector x hx hs V i k).differentiableAt (by simp)).hasDerivAt
  have hE := ((contDiffAt_spectralChartLineEigenvalue x hx hs V i).differentiableAt (by simp)).hasDerivAt
  have hl := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (spectralChart_hasDerivAt_entryLine x V j k 0).mul (hu k))
  have hr := hE.mul (hu j)
  have he : (fun t : ℝ => ∑ k,
      ((Matrix.diagonal (fun k => (x k : ℂ))) j k + (t : ℂ) * V j k) *
        spectralChartLineEigenvector x V i k t) =
      (fun t => spectralChartLineEigenvalue x V i t * spectralChartLineEigenvector x V i j t) :=
    funext (spectralChartLine_eigenpair x V hV i j)
  simp only [Pi.mul_apply] at hl hr
  rw [he] at hl
  have hd := hl.unique hr
  simp only [Complex.ofReal_zero, zero_mul, add_zero,
    spectralChartLineEigenvector_zero x hx hs,
    spectralChartLineEigenvalue_zero x hx, Finset.sum_add_distrib,
    Matrix.diagonal_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_false, hji] at hd
  have hn : ((x i-x j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (fun he => hji (hs he).symm))
  apply (eq_div_iff hn).mpr
  push_cast
  linear_combination -hd

end GLNSpde
