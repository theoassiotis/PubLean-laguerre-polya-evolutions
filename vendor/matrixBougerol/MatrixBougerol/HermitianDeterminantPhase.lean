module

public import MatrixBougerol.HuaPickrellComplexPowers
public import CauchyMoments.HermitianComplexAlgebra
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The actual unwrapped Hermitian determinant phase is the trace of arctan
under real continuous functional calculus. It retains the paper's separate
spectral branches and is not a principal logarithm of a whole determinant. -/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments

namespace MatrixBougerol.HermitianDeterminantPhase

noncomputable def phase (N : ℕ) (H : HermitianMatrix N) : ℝ :=
  (Matrix.trace (cfc Real.arctan (H : Matrix (Fin N) (Fin N) ℂ))).re

noncomputable def determinant (N : ℕ) (H : HermitianMatrix N) : ℂ :=
  Matrix.det (1 + Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))

lemma phase_eq_spectral_sum (N : ℕ) (H : HermitianMatrix N) :
    phase N H = ∑ i : Fin N, Real.arctan (H.isHermitian.eigenvalues i) := by
  rw [phase, trace_real_cfc_of_isHermitian _ H.isHermitian]
  simp only [Complex.re_sum, Complex.ofReal_re]

lemma continuous_phase (N : ℕ) : Continuous (phase N) := by
  have hc : Continuous (fun H : HermitianMatrix N =>
      cfc Real.arctan (H : Matrix (Fin N) (Fin N) ℂ)) :=
    Continuous.cfc_of_mem_nhdsSet _ (s := Set.univ) (by simp)
      continuous_subtype_val (fun H => H.property) Real.continuous_arctan.continuousOn
  exact Complex.continuous_re.comp hc.matrix_trace

lemma continuous_determinant (N : ℕ) : Continuous (determinant N) := by
  exact (continuous_const.add (continuous_subtype_val.const_smul Complex.I)).matrix_det

lemma one_add_I_smul_eq_cfc (N : ℕ) (H : HermitianMatrix N) :
    (1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • (H : Matrix (Fin N) (Fin N) ℂ) =
      hermitianComplexCFC (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun x : ℝ => 1 + (x : ℂ) * Complex.I) := by
  have hf : (fun x : ℝ => 1 + (x : ℂ) * Complex.I) =
      fun x : ℝ => (1 : ℂ) + Complex.I * (x : ℂ) := by funext x; ring
  rw [hf, ← hermitianComplexCFC_add, hermitianComplexCFC_const,
    ← hermitianComplexCFC_smul, hermitianComplexCFC_id, one_smul]

lemma determinant_eq_spectral_prod (N : ℕ) (H : HermitianMatrix N) :
    determinant N H = ∏ i : Fin N, (1 + (H.isHermitian.eigenvalues i : ℂ) * Complex.I) := by
  rw [determinant, one_add_I_smul_eq_cfc, det_hermitianComplexCFC]

lemma determinant_ne_zero (N : ℕ) (H : HermitianMatrix N) : determinant N H ≠ 0 := by
  rw [determinant_eq_spectral_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ h
  have hr := congrArg Complex.re h
  norm_num at hr

lemma scalar_phase (x : ℝ) :
    Complex.exp ((Real.arctan x : ℂ) * Complex.I) =
      (1 + (x : ℂ)*Complex.I) / (‖1 + (x : ℂ)*Complex.I‖ : ℂ) := by
  have hz : (1 + (x : ℂ)*Complex.I) ≠ 0 := by intro h; have hh := congrArg Complex.re h; norm_num at hh
  have hn : (‖1 + (x : ℂ)*Complex.I‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply (eq_div_iff hn).mpr
  have h := Complex.norm_mul_exp_arg_mul_I (1 + (x : ℂ)*Complex.I)
  rw [HuaPickrellMatrix.arg_one_add_mul_I] at h
  simpa only [mul_comm] using h

/-- Exact global determinant phase, with the continuous sum of individual
arctangents; no global principal-log equality is asserted. -/
theorem exp_phase_eq_normalized_determinant (N : ℕ) (H : HermitianMatrix N) :
    Complex.exp ((phase N H : ℂ) * Complex.I) = determinant N H / (‖determinant N H‖ : ℂ) := by
  rw [phase_eq_spectral_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [scalar_phase]
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod, ← norm_prod, ← determinant_eq_spectral_prod]

end MatrixBougerol.HermitianDeterminantPhase
