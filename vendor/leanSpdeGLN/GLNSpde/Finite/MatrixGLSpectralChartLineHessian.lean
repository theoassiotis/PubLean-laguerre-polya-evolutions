module

public import GLNSpde.Finite.MatrixGLSpectralChartLineGradient

/-! Second variation of the actual ordered spectral coordinate, obtained
from its genuine smooth adjugate eigenvector and the eigenpair identity. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The second derivative of the actual ordered eigenvalue along a
Hermitian line has the exact gap-denominator formula. -/
theorem spectralChartLineEigenvalue_second_deriv {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n)
    (hV : V.IsHermitian) (i : Fin n) :
    deriv (deriv (spectralChartLineEigenvalue x V i)) 0 =
      2 * ∑ j ∈ Finset.univ.erase i, V i j * V j i / ((x i-x j : ℝ) : ℂ) := by
  classical
  let a (j : Fin n) (t : ℝ) : ℂ := (Matrix.diagonal (fun k => (x k : ℂ))) i j + (t : ℂ) * V i j
  let u (j : Fin n) := spectralChartLineEigenvector x V i j
  let e := spectralChartLineEigenvalue x V i
  have ha (j : Fin n) : ContDiffAt ℝ ∞ (a j) 0 := by
    dsimp [a]
    exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const)
  have hu (j : Fin n) : ContDiffAt ℝ ∞ (u j) 0 :=
    contDiffAt_spectralChartLineEigenvector x hx hs V i j
  have he : ContDiffAt ℝ ∞ e 0 := contDiffAt_spectralChartLineEigenvalue x hx hs V i
  have hda (j : Fin n) : deriv (a j) = (fun _ => V i j) :=
    funext fun t => (spectralChart_hasDerivAt_entryLine x V i j t).deriv
  have hdda (j : Fin n) : deriv (deriv (a j)) 0 = 0 := by
    rw [hda]
    exact deriv_const 0 _
  have hprod (j : Fin n) : deriv (deriv (fun t => a j t * u j t)) 0 =
      2 * V i j * deriv (u j) 0 + a j 0 * deriv (deriv (u j)) 0 := by
    have hh := (spectralChart_hasDerivAt_deriv_mul (a j) (u j) 0 (ha j) (hu j)).deriv
    simpa only [hda, deriv_const, zero_mul, zero_add] using hh
  have hl := (spectralChart_hasDerivAt_deriv_sum (fun j t => a j t * u j t) 0
    (fun j => (ha j).mul (hu j))).deriv
  have hr := (spectralChart_hasDerivAt_deriv_mul e (u i) 0 he (hu i)).deriv
  have hself := spectralChartLineEigenvector_self_derivatives x hx hs V i
  have hfun : (fun t => ∑ j, a j t * u j t) = (fun t => e t * u i t) :=
    funext (spectralChartLine_eigenpair x V hV i i)
  rw [hfun] at hl
  have hd := hl.symm.trans hr
  simp only [hprod] at hd
  dsimp only [u, e] at hd
  simp only [a, Complex.ofReal_zero, zero_mul, add_zero,
    Finset.sum_add_distrib, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    spectralChartLineEigenvalue_zero x hx, spectralChartLineEigenvector_zero x hx hs,
    ite_true, hself.1, hself.2, mul_zero, zero_add, add_zero, mul_one] at hd
  have hd' : (∑ j, 2 * V i j * deriv (u j) 0) = deriv (deriv e) 0 := by
    simpa only [u, e] using hd
  rw [← hd']
  have hsum := Finset.sum_erase_add Finset.univ (fun j => 2 * V i j * deriv (u j) 0) (Finset.mem_univ i)
  have herase : (∑ j, 2 * V i j * deriv (u j) 0) =
      ∑ j ∈ Finset.univ.erase i, 2 * V i j * deriv (u j) 0 := by
    simpa only [u, hself.1, mul_zero, add_zero] using hsum.symm
  rw [herase]
  dsimp only [u]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [spectralChartLineEigenvector_deriv_of_ne x hx hs V hV i j (Finset.mem_erase.mp hj).1]
  ring

end GLNSpde
