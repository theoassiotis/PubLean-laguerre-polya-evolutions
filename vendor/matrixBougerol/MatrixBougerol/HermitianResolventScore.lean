module

public import MatrixBougerol.HuaPickrellGeneratorBalance

/-! Actual Hermitian matrix resolvents and trace contractions identifying
the source Hua–Pickrell score. These algebraic identities do not postulate
a density derivative or invariant diffusion law. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace MatrixBougerol.HermitianResolventScore

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma one_add_I_mul_one_sub_I (X : Matrix n n ℂ) :
    (1+Complex.I • X)*(1-Complex.I • X)=1+X^2 := by
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, pow_two]
  abel

lemma gramInverse_isHermitian (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ((1+X^2)⁻¹).IsHermitian := (Matrix.isHermitian_one.add (hX.pow 2)).inv

lemma gramInverse_mul_self_comm (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (1+X^2)⁻¹*X = X*(1+X^2)⁻¹ := by
  let _ := (HuaPickrellGeneratorBalance.one_add_sq_isUnit X hX).invertible
  have hc : X*(1+X^2)=(1+X^2)*X := by noncomm_ring
  calc
    _ = (1+X^2)⁻¹*X*((1+X^2)*(1+X^2)⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = (1+X^2)⁻¹*(X*(1+X^2))*(1+X^2)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = X*(1+X^2)⁻¹ := by rw [hc, ← Matrix.mul_assoc _ (1+X^2), Matrix.inv_mul_of_invertible, Matrix.one_mul]

lemma self_mul_gramInverse_isHermitian (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (X*(1+X^2)⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (gramInverse_isHermitian X hX).eq,
    hX.eq, gramInverse_mul_self_comm X hX]

lemma one_add_I_smul_isUnit (X : Matrix n n ℂ) (hX : X.IsHermitian) : IsUnit (1+Complex.I • X) := by
  let _ := (HuaPickrellGeneratorBalance.one_add_sq_isUnit X hX).invertible
  have hi : (1+Complex.I • X)*((1-Complex.I • X)*(1+X^2)⁻¹)=1 := by
    rw [← Matrix.mul_assoc, one_add_I_mul_one_sub_I, Matrix.mul_inv_of_invertible]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hi)

/-- Literal nonsingular inverse, not a formal resolvent symbol. -/
theorem one_add_I_smul_inv (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (1+Complex.I • X)⁻¹ = (1-Complex.I • X)*(1+X^2)⁻¹ := by
  let _ := (HuaPickrellGeneratorBalance.one_add_sq_isUnit X hX).invertible
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, one_add_I_mul_one_sub_I, Matrix.mul_inv_of_invertible]

omit [DecidableEq n] in
lemma trace_mul_im_eq_zero (H K : Matrix n n ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (Matrix.trace (H*K)).im=0 := by
  have hz : star (Matrix.trace (H*K))=Matrix.trace (H*K) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, hK.eq, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hz
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

lemma trace_I_resolvent (X H : Matrix n n ℂ) (hX : X.IsHermitian) :
    Matrix.trace ((Complex.I • H)*(1+Complex.I • X)⁻¹) =
      Matrix.trace (H*X*(1+X^2)⁻¹)+Complex.I*Matrix.trace (H*(1+X^2)⁻¹) := by
  rw [one_add_I_smul_inv X hX]
  have he : (Complex.I • H)*((1-Complex.I • X)*(1+X^2)⁻¹) =
      H*X*(1+X^2)⁻¹+Complex.I • (H*(1+X^2)⁻¹) := by
    simp only [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  rw [he, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- Real and imaginary trace contractions use actual Hermitian tangent
matrices and the actual inverse of I+iX. -/
theorem trace_I_resolvent_re_im (X H : Matrix n n ℂ) (hX : X.IsHermitian) (hH : H.IsHermitian) :
    (Matrix.trace ((Complex.I • H)*(1+Complex.I • X)⁻¹)).re =
        (Matrix.trace (H*X*(1+X^2)⁻¹)).re ∧
      (Matrix.trace ((Complex.I • H)*(1+Complex.I • X)⁻¹)).im =
        (Matrix.trace (H*(1+X^2)⁻¹)).re := by
  have hq := trace_mul_im_eq_zero H _ hH (gramInverse_isHermitian X hX)
  have hxq := trace_mul_im_eq_zero H _ hH (self_mul_gramInverse_isHermitian X hX)
  rw [← Matrix.mul_assoc] at hxq
  rw [trace_I_resolvent X H hX]
  constructor <;> simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, hq, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    hxq, zero_add]

/-- The equivalent contractions without an external i, useful for the
actual unwrapped determinant-phase derivative. -/
theorem trace_resolvent_re_im (X H : Matrix n n ℂ) (hX : X.IsHermitian) (hH : H.IsHermitian) :
    (Matrix.trace (H*(1+Complex.I • X)⁻¹)).re = (Matrix.trace (H*(1+X^2)⁻¹)).re ∧
      (Matrix.trace (H*(1+Complex.I • X)⁻¹)).im = -(Matrix.trace (H*X*(1+X^2)⁻¹)).re := by
  have h := trace_I_resolvent_re_im X H hX hH
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add] at h
  exact ⟨h.2,by linarith only [h.1]⟩

lemma densityScoreCandidate_isHermitian (s : ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (HuaPickrellGeneratorBalance.densityScoreCandidate s X).IsHermitian := by
  exact ((self_mul_gramInverse_isHermitian X hX).smul (by simp [IsSelfAdjoint])).add
    ((gramInverse_isHermitian X hX).smul (by simp [IsSelfAdjoint]))

/-- Exact real HS pairing of the source candidate with a Hermitian tangent.
Together with the actual log-modulus and unwrapped-phase derivative producers,
this identifies the density score without a gradient assumption. -/
theorem densityScoreCandidate_trace_resolvent (s : ℂ) (X H : Matrix n n ℂ)
    (hX : X.IsHermitian) (hH : H.IsHermitian) :
    (Matrix.trace (H*HuaPickrellGeneratorBalance.densityScoreCandidate s X)).re =
      (-2*(s.re+(Fintype.card n:ℝ)))*(Matrix.trace ((Complex.I • H)*(1+Complex.I • X)⁻¹)).re+
        (2*s.im)*(Matrix.trace ((Complex.I • H)*(1+Complex.I • X)⁻¹)).im := by
  rw [(trace_I_resolvent_re_im X H hX hH).1,(trace_I_resolvent_re_im X H hX hH).2]
  simp only [HuaPickrellGeneratorBalance.densityScoreCandidate, Matrix.mul_add,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
    Complex.real_smul, Matrix.mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end MatrixBougerol.HermitianResolventScore
