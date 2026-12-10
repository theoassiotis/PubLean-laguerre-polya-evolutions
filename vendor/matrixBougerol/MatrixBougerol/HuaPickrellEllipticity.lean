module

public import MatrixBougerol.HuaPickrellGeneratorBalanceCovariance
public import MatrixBougerol.HermitianFunctionalLipschitz

/-! Actual source uniform ellipticity in the real Hilbert–Schmidt energy.
The HS pairing/energy are literal trace/entry formulas; the matrix operator
norm is not declared to come from a Hilbert-space inner product. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open MatrixBougerol.HuaPickrellGeneratorBalance MatrixBougerol.HermitianFunctionalLipschitz

namespace MatrixBougerol.HuaPickrellEllipticity

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def hsPair (A B : Matrix n n ℂ) : ℝ := (Matrix.trace (Aᴴ*B)).re

omit [DecidableEq n] in
lemma hsPair_self (A : Matrix n n ℂ) : hsPair A A = matrixEnergy A := matrixEnergy_eq_trace A |>.symm

omit [DecidableEq n] in
lemma matrixEnergy_nonneg (A : Matrix n n ℂ) : 0 ≤ matrixEnergy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
lemma matrixEnergy_eq_zero_iff (A : Matrix n n ℂ) : matrixEnergy A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hj : ‖A i j‖^2 ≤ ∑ k, ‖A i k‖^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖A i k‖) (Finset.mem_univ j)
    have hi : (∑ k, ‖A i k‖^2) ≤ matrixEnergy A :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖A k l‖) (Finset.mem_univ i)
    have hz : ‖A i j‖ = 0 := by
      have hh := hj.trans hi
      rw [h] at hh
      nlinarith only [hh, norm_nonneg (A i j)]
    exact norm_eq_zero.mp hz
  · intro h
    rw [h]
    simp only [matrixEnergy, Matrix.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]

omit [DecidableEq n] in
lemma matrixEnergy_pos_of_ne_zero (A : Matrix n n ℂ) (hA : A ≠ 0) : 0 < matrixEnergy A := by
  refine lt_of_le_of_ne (matrixEnergy_nonneg A) ?_
  intro h
  exact hA ((matrixEnergy_eq_zero_iff A).mp h.symm)

omit [DecidableEq n] in
lemma hsPair_sum {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (A : ι → Matrix n n ℂ) :
    hsPair H (∑ i, A i) = ∑ i, hsPair H (A i) := by
  simp only [hsPair, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

omit [DecidableEq n] in
lemma hsPair_real_smul (H A : Matrix n n ℂ) (r : ℝ) : hsPair H (r • A) = r * hsPair H A := by
  simp only [hsPair, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact HS energy identity behind source uniform ellipticity. -/
theorem covariance_hs_energy (X H : Matrix n n ℂ) (hX : X.IsHermitian) (hH : H.IsHermitian) :
    hsPair H (covarianceOperator X H) = 2*matrixEnergy H+2*matrixEnergy (X*H) := by
  have he : H*covarianceOperator X H =
      (H*H+H*H)+(H*X*X*H+H*H*(X*X)) := by
    unfold covarianceOperator
    noncomm_ring
  have ht : Matrix.trace (H*H*(X*X)) = Matrix.trace (H*X*X*H) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm H (H*X*X)
  rw [hsPair, hH.eq, he]
  simp only [Matrix.trace_add, Complex.add_re, ht]
  rw [matrixEnergy_eq_trace, matrixEnergy_eq_trace, Matrix.conjTranspose_mul, hH.eq, hX.eq]
  simp only [Matrix.mul_assoc]
  ring

/-- Uniform real-HS ellipticity; the constant is 2 with the paper's actual
variance-dt real and imaginary Brownian coordinate normalization. -/
theorem covariance_uniform_hs_ellipticity (X H : Matrix n n ℂ)
    (hX : X.IsHermitian) (hH : H.IsHermitian) :
    2*hsPair H H ≤ hsPair H (covarianceOperator X H) := by
  rw [hsPair_self, covariance_hs_energy X H hX hH]
  linarith only [matrixEnergy_nonneg (X*H)]

/-- The actual source driver coefficient squares equal the derived
covariance energy, before any lower-bound estimate is taken. -/
theorem source_noise_hs_square_sum (X H : Matrix n n ℂ)
    (hX : X.IsHermitian) (hH : H.IsHermitian) :
    (∑ a : n × n × Bool, hsPair H (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X)^2) =
      hsPair H (covarianceOperator X H) := by
  have hc (a : n × n × Bool) :
      (Matrix.trace (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X*H)).re =
      hsPair H (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X) := by
    rw [hsPair, hH.eq, Matrix.trace_mul_comm]
  have h := congrArg (hsPair H) (source_noise_HS_covariance X H hX hH)
  simpa only [hsPair_sum, hsPair_real_smul, hc, pow_two] using h

/-- Actual source noise is uniformly elliptic on Hermitian tangents. -/
theorem source_noise_uniform_hs_ellipticity (X H : Matrix n n ℂ)
    (hX : X.IsHermitian) (hH : H.IsHermitian) :
    2*hsPair H H ≤ ∑ a : n × n × Bool,
      hsPair H (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X)^2 := by
  rw [source_noise_hs_square_sum X H hX hH]
  exact covariance_uniform_hs_ellipticity X H hX hH

/-- Every nonzero actual Hermitian tangent has strictly positive source
noise energy. No nonempty-dimension assumption is added. -/
theorem source_noise_hs_energy_pos (X H : Matrix n n ℂ)
    (hX : X.IsHermitian) (hH : H.IsHermitian) (hH0 : H ≠ 0) :
    0 < ∑ a : n × n × Bool, hsPair H (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X)^2 := by
  have h := source_noise_uniform_hs_ellipticity X H hX hH
  rw [hsPair_self] at h
  exact (mul_pos (by norm_num) (matrixEnergy_pos_of_ne_zero H hH0)).trans_le h

end MatrixBougerol.HuaPickrellEllipticity
