module

public import MatrixBougerol.HuaPickrellGeneratorBalanceFrame
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual real Fréchet derivative of the polynomial matrix covariance
operator, and its exact Hermitian HS-frame contraction. No density-gradient
identity or semigroup invariance is inferred from this calculation. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace MatrixBougerol.HuaPickrellGeneratorBalance

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def covarianceOperator (X H : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + X^2) * H + H * (1 + X^2)

noncomputable def squareDerivative (X : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ContinuousLinearMap.mul ℝ (Matrix n n ℂ) X + (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip X

noncomputable def covarianceDerivative (X H : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip H).comp (squareDerivative X) +
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) H).comp (squareDerivative X)

lemma covarianceDerivative_apply (X H K : Matrix n n ℂ) :
    covarianceDerivative X H K = (X*K+K*X)*H+H*(X*K+K*X) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- This is an actual Fréchet derivative of the covariance polynomial,
not a formally declared directional derivative. -/
theorem hasFDerivAt_covarianceOperator (X H : Matrix n n ℂ) :
    HasFDerivAt (fun Y : Matrix n n ℂ => covarianceOperator Y H) (covarianceDerivative X H) X := by
  have hid : HasFDerivAt (fun Y : Matrix n n ℂ => Y) (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) X :=
    hasFDerivAt_id X
  have hs : HasFDerivAt (fun Y : Matrix n n ℂ => Y*Y) (squareDerivative X) X := by
    convert hid.mul' hid using 1
    ext K
    rfl
  have ha : HasFDerivAt (fun Y : Matrix n n ℂ => 1+Y*Y) (squareDerivative X) X := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix n n ℂ) X).add hs
    convert hh using 1
    exact (zero_add _).symm
  convert (ha.mul_const' H).add (ha.const_mul H) using 1
  · funext Y
    simp only [covarianceOperator, pow_two, Pi.add_apply]
  · ext K
    rfl

noncomputable def covarianceFrameDivergence (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : n × n × Bool, covarianceDerivative X (hermitianFrame a) (hermitianFrame a)

/-- Actual derivative contraction in the proved Hermitian Parseval frame.
The full divergence is 2N X+2Tr(X)I, so the generator's half-divergence is
N X+Tr(X)I. This identity holds for all complex X. -/
theorem covarianceFrameDivergence_eq (X : Matrix n n ℂ) :
    covarianceFrameDivergence X = (2 * (Fintype.card n : ℂ)) • X +
      (2 * Matrix.trace X) • (1 : Matrix n n ℂ) := by
  have he (a : n × n × Bool) : covarianceDerivative X (hermitianFrame a) (hermitianFrame a) =
      X*(hermitianFrame a*hermitianFrame a) +
        (hermitianFrame a*X*hermitianFrame a+hermitianFrame a*X*hermitianFrame a) +
        (hermitianFrame a*hermitianFrame a)*X := by
    rw [covarianceDerivative_apply]
    noncomm_ring
  simp only [covarianceFrameDivergence, he, Finset.sum_add_distrib,
    ← Matrix.mul_sum, ← Matrix.sum_mul, hermitianFrame_square_sum, hermitianFrame_sandwich_sum]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_eq_mul]
  ring

end MatrixBougerol.HuaPickrellGeneratorBalance
