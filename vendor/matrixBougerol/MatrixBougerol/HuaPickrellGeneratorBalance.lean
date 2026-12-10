module

public import MatrixBougerol.HuaPickrellGeneratorBalanceDerivative
public import MatrixBougerol.SDECoefficients

/-! Exact covariance/divergence/candidate-score algebra for the source drift.
The score below is a literal candidate formula, not an asserted Fréchet
gradient of the Hua–Pickrell density. No semigroup invariance is concluded. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace MatrixBougerol.HuaPickrellGeneratorBalance

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma one_add_sq_isUnit (X : Matrix n n ℂ) (hX : X.IsHermitian) : IsUnit (1 + X^2) := by
  simpa only [hX.eq, pow_two] using (HermitianNormalization.gram_posDef X).isUnit

lemma covarianceOperator_add (X H K : Matrix n n ℂ) :
    covarianceOperator X (H+K) = covarianceOperator X H + covarianceOperator X K := by
  unfold covarianceOperator
  noncomm_ring

lemma covarianceOperator_smul (X H : Matrix n n ℂ) (r : ℝ) :
    covarianceOperator X (r • H) = r • covarianceOperator X H := by
  simp only [covarianceOperator, Matrix.mul_smul, Matrix.smul_mul, smul_add]

lemma covarianceOperator_inv (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    covarianceOperator X (1 + X^2)⁻¹ = (2 : ℝ) • (1 : Matrix n n ℂ) := by
  let _ := (one_add_sq_isUnit X hX).invertible
  rw [covarianceOperator, Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible]
  rw [two_smul ℝ]

lemma covarianceOperator_mul_inv (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    covarianceOperator X (X * (1 + X^2)⁻¹) = (2 : ℝ) • X := by
  let _ := (one_add_sq_isUnit X hX).invertible
  have hc : (1+X^2)*X = X*(1+X^2) := by noncomm_ring
  unfold covarianceOperator
  rw [← Matrix.mul_assoc (1+X^2), hc, Matrix.mul_assoc X (1+X^2),
    Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.mul_one, two_smul ℝ]

/-- Literal source candidate for ∇logρ in real HS coordinates. The actual
trace-functional-calculus gradient identity remains a separate dependency. -/
noncomputable def densityScoreCandidate (s : ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (-2 * (s.re + (Fintype.card n : ℝ))) • (X * (1+X^2)⁻¹) +
    (2 * s.im) • (1+X^2)⁻¹

/-- The covariance applied to the explicit candidate score has the exact
source factors and positive imaginary-parameter sign. -/
theorem half_covariance_densityScoreCandidate (s : ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (1/2 : ℝ) • covarianceOperator X (densityScoreCandidate s X) =
      (-2 * (s.re + (Fintype.card n : ℝ))) • X + (2*s.im) • (1 : Matrix n n ℂ) := by
  rw [densityScoreCandidate, covarianceOperator_add, covarianceOperator_smul,
    covarianceOperator_smul, covarianceOperator_mul_inv X hX, covarianceOperator_inv X hX]
  simp only [smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Exact matrix algebra matching equation(6). This does not assert that the
candidate is the actual density gradient or that the diffusion is invariant. -/
theorem source_drift_generator_balance (s : ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (1/2 : ℝ) • covarianceFrameDivergence X +
      (1/2 : ℝ) • covarianceOperator X (densityScoreCandidate s X) = SDECoefficients.drift s X := by
  rw [covarianceFrameDivergence_eq, half_covariance_densityScoreCandidate s X hX]
  ext i j
  apply Complex.ext <;>
    simp [SDECoefficients.drift, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

end MatrixBougerol.HuaPickrellGeneratorBalance
