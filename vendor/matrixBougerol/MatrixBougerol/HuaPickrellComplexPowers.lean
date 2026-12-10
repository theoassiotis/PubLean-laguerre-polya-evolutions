module

public import MatrixBougerol.HuaPickrellMatrixWeight
public import CauchyMoments.HermitianComplexAlgebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-!
# The separate complex-power branches in the Hua–Pickrell density

Each scalar factor `1 ± ix` has positive real part. Its principal logarithm
therefore has argument `± arctan x`, and the conjugate-exponent product in
equation (4) is the positive real scalar weight in equation (5).

The matrix identity retains both individual functional-calculus powers and
their determinants. It never replaces them by a principal power of the
determinant of `I ± iH`, which would discard spectral branch information.
-/

@[expose] public section

namespace MatrixBougerol.HuaPickrellMatrix

theorem norm_one_add_mul_I (x : ℝ) :
    ‖1 + (x : ℂ) * Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
  simp [Complex.norm_def, Complex.normSq_apply, pow_two]

theorem arg_one_add_mul_I (x : ℝ) :
    Complex.arg (1 + (x : ℂ) * Complex.I) = Real.arctan x := by
  rw [Complex.arg, ite_eq_left (by simp : 0 ≤ (1 + (x : ℂ) * Complex.I).re),
    norm_one_add_mul_I, Real.arctan_eq_arcsin]
  simp

theorem log_one_add_mul_I (x : ℝ) :
    Complex.log (1 + (x : ℂ) * Complex.I) =
      (Real.log (1 + x ^ 2) / 2 : ℝ) + (Real.arctan x : ℂ) * Complex.I := by
  rw [Complex.log, norm_one_add_mul_I, arg_one_add_mul_I,
    Real.log_sqrt (by positivity)]

theorem log_one_sub_mul_I (x : ℝ) :
    Complex.log (1 - (x : ℂ) * Complex.I) =
      (Real.log (1 + x ^ 2) / 2 : ℝ) - (Real.arctan x : ℂ) * Complex.I := by
  have he : 1 - (x : ℂ) * Complex.I = 1 + ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, log_one_add_mul_I]
  simp only [neg_sq, Real.arctan_neg, Complex.ofReal_neg]
  ring

/-- The two principal scalar powers in equation (4) give precisely the
positive real scalar weight in equation (5). -/
theorem scalar_complex_powers_eq_weight (s : ℂ) (N : ℕ) (x : ℝ) :
    (1 + (x : ℂ) * Complex.I) ^ (-s - (N : ℂ)) *
        (1 - (x : ℂ) * Complex.I) ^ (-star s - (N : ℂ)) =
      (scalarWeight s N x : ℂ) := by
  have hp : 1 + (x : ℂ) * Complex.I ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
  have hm : 1 - (x : ℂ) * Complex.I ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
  rw [Complex.cpow_def_of_ne_zero hp, Complex.cpow_def_of_ne_zero hm,
    ← Complex.exp_add, scalarWeight_eq_exp, Complex.ofReal_exp,
    log_one_add_mul_I, log_one_sub_mul_I]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem matrixWeight_eq_spectral_complex_powers (s : ℂ) (N : ℕ)
    (H : CauchyMoments.HermitianMatrix N) :
    (matrixWeight s N H : ℂ) =
      ∏ i : Fin N,
        (1 + (H.isHermitian.eigenvalues i : ℂ) * Complex.I) ^ (-s - (N : ℂ)) *
          (1 - (H.isHermitian.eigenvalues i : ℂ) * Complex.I) ^ (-star s - (N : ℂ)) := by
  rw [matrixWeight_eq_prod, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (scalar_complex_powers_eq_weight s N _).symm

/-- Determinants of the two separate spectral matrix powers, with their
individual principal branches retained, recover the positive matrix weight. -/
theorem det_complex_powers_eq_matrixWeight (s : ℂ) (N : ℕ)
    (H : CauchyMoments.HermitianMatrix N) :
    Matrix.det (CauchyMoments.hermitianComplexCFC
        (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun x : ℝ => (1 + (x : ℂ) * Complex.I) ^ (-s - (N : ℂ)))) *
      Matrix.det (CauchyMoments.hermitianComplexCFC
        (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun x : ℝ => (1 - (x : ℂ) * Complex.I) ^ (-star s - (N : ℂ)))) =
      (matrixWeight s N H : ℂ) := by
  rw [CauchyMoments.det_hermitianComplexCFC, CauchyMoments.det_hermitianComplexCFC,
    ← Finset.prod_mul_distrib, matrixWeight_eq_spectral_complex_powers]

end MatrixBougerol.HuaPickrellMatrix
