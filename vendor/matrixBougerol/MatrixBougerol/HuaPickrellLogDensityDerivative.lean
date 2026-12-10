module

public import MatrixBougerol.HermitianDeterminantPhaseWeight
public import MatrixBougerol.MatrixLogDetDifferential
public import MatrixBougerol.HermitianResolventScore
public import MatrixBougerol.HuaPickrellMatrixMeasure

/-! Actual real Fréchet derivatives of the independent finite-dimensional
Hua–Pickrell matrix weight and normalized density, on the genuine Hermitian
carrier. Their differential is represented by the real HS trace pairing.
No Hilbert-space gradient for the operator norm, or invariant law, is claimed. -/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments
open MatrixBougerol.HermitianDeterminantPhase MatrixBougerol.HuaPickrellMatrix

namespace MatrixBougerol.HuaPickrellLogDensityDerivative

noncomputable def logModulusDifferential (N : ℕ) (H : HermitianMatrix N) :
    HermitianMatrix N →L[ℝ] ℝ :=
  (MatrixLogDetDifferential.logNormDetDifferential
    (1+Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))).comp (plusIDifferential N)

/-- The actual real Fréchet derivative of the determinant log-modulus,
restricted to the actual Hermitian carrier. -/
theorem hasFDerivAt_logModulus (N : ℕ) (H : HermitianMatrix N) :
    HasFDerivAt (fun K : HermitianMatrix N => Real.log ‖determinant N K‖)
      (logModulusDifferential N H) H := by
  exact (MatrixLogDetDifferential.hasFDerivAt_logNormDet _
    (HermitianResolventScore.one_add_I_smul_isUnit _ H.isHermitian)).comp H
      (hasFDerivAt_one_add_I_smul N H)

lemma logModulusDifferential_apply (N : ℕ) (H K : HermitianMatrix N) :
    logModulusDifferential N H K =
      (Matrix.trace ((Complex.I • (K : Matrix (Fin N) (Fin N) ℂ))*
        (1+Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))⁻¹)).re := by
  rw [logModulusDifferential, ContinuousLinearMap.comp_apply,
    MatrixLogDetDifferential.logNormDetDifferential_apply _ _
      (HermitianResolventScore.one_add_I_smul_isUnit _ H.isHermitian)]
  rfl

/-- Literal real continuous linear trace functional representing the score.
This definition does not assert differentiability of the source density. -/
noncomputable def logWeightDifferential (s : ℂ) (N : ℕ) (H : HermitianMatrix N) :
    HermitianMatrix N →L[ℝ] ℝ :=
  { toFun := fun K => (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
      HuaPickrellGeneratorBalance.densityScoreCandidate s (H : Matrix (Fin N) (Fin N) ℂ))).re
    map_add' := fun K L => by simp [Matrix.add_mul, Matrix.trace_add]
    map_smul' := fun r K => by simp [Matrix.trace_smul, Complex.real_smul]
    cont := by
      exact Complex.continuous_re.comp
        (continuous_subtype_val.mul continuous_const).matrix_trace }

lemma logWeightDifferential_apply (s : ℂ) (N : ℕ) (H K : HermitianMatrix N) :
    logWeightDifferential s N H K = (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
      HuaPickrellGeneratorBalance.densityScoreCandidate s (H : Matrix (Fin N) (Fin N) ℂ))).re := rfl

/-- The actual determinant and unwrapped spectral phase differentials combine
into the source score trace functional, with the exact complex parameter sign. -/
lemma logWeightDifferential_eq (s : ℂ) (N : ℕ) (H : HermitianMatrix N) :
    logWeightDifferential s N H = (-2*(s.re+(N:ℝ))) • logModulusDifferential N H +
      (2*s.im) • phaseDifferential N H := by
  apply ContinuousLinearMap.ext
  intro K
  rw [_root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    logModulusDifferential_apply, phaseDifferential_apply, logWeightDifferential_apply]
  have hp : (Matrix.trace ((Complex.I • (K : Matrix (Fin N) (Fin N) ℂ))*
      (1+Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))⁻¹)).im =
      (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
        (1+Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))⁻¹)).re := by
    rw [Matrix.smul_mul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  simpa only [Fintype.card_fin, hp] using
    HermitianResolventScore.densityScoreCandidate_trace_resolvent s
      (H : Matrix (Fin N) (Fin N) ℂ) (K : Matrix (Fin N) (Fin N) ℂ) H.isHermitian K.isHermitian

/-- Actual Fréchet differentiation of the paper's positive, independently
defined spectral matrix weight. The branch-correct logarithmic potential
identity is proved upstream, not a hypothesis of this theorem. -/
theorem hasFDerivAt_log_matrixWeight (s : ℂ) (N : ℕ) (H : HermitianMatrix N) :
    HasFDerivAt (fun K => Real.log (matrixWeight s N K)) (logWeightDifferential s N H) H := by
  have he : (fun K : HermitianMatrix N => Real.log (matrixWeight s N K)) =
      fun K => (-2*(s.re+(N:ℝ)))*Real.log ‖determinant N K‖ + (2*s.im)*phase N K :=
    funext (log_matrixWeight_eq_potential s N)
  rw [he,logWeightDifferential_eq]
  exact (HasFDerivAt.const_mul (𝕜 := ℝ) (hasFDerivAt_logModulus N H) (-2*(s.re+(N:ℝ)))).add
    (HasFDerivAt.const_mul (𝕜 := ℝ) (hasFDerivAt_phase N H) (2*s.im))

/-- The actual positive matrix weight has the score-times-weight differential. -/
theorem hasFDerivAt_matrixWeight (s : ℂ) (N : ℕ) (H : HermitianMatrix N) :
    HasFDerivAt (matrixWeight s N) ((matrixWeight s N H) • logWeightDifferential s N H) H := by
  have h := (hasFDerivAt_log_matrixWeight s N H).exp
  have he : (fun K : HermitianMatrix N => Real.exp (Real.log (matrixWeight s N K))) = matrixWeight s N :=
    funext fun K => Real.exp_log (matrixWeight_pos s N K)
  rwa [he,Real.exp_log (matrixWeight_pos s N H)] at h

/-- The normalizing factor is a positive scalar constant on the paper's
parameter range, so the actual normalized logarithmic density has the same
differential on the entire genuine Hermitian carrier. -/
theorem hasFDerivAt_log_matrixDensity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (H : HermitianMatrix N) :
    HasFDerivAt (fun K => Real.log (matrixDensity s N hs K)) (logWeightDifferential s N H) H := by
  have he : (fun K : HermitianMatrix N => Real.log (matrixDensity s N hs K)) =
      fun K => Real.log (matrixWeight s N K)-Real.log (matrixNormalizer s N) := by
    funext K
    exact Real.log_div (matrixWeight_pos s N K).ne' (matrixNormalizer_pos s N hs).ne'
  rw [he]
  exact (hasFDerivAt_log_matrixWeight s N H).sub_const _

/-- Actual normalized density differential, represented by the same HS
trace functional multiplied by the actual entry-volume density. -/
theorem hasFDerivAt_matrixDensity (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (H : HermitianMatrix N) :
    HasFDerivAt (matrixDensity s N hs) ((matrixDensity s N hs H) • logWeightDifferential s N H) H := by
  have h := HasFDerivAt.const_mul (𝕜 := ℝ) (hasFDerivAt_matrixWeight s N H) (matrixNormalizer s N)⁻¹
  have he : (fun K : HermitianMatrix N => (matrixNormalizer s N)⁻¹*matrixWeight s N K) =
      matrixDensity s N hs := by
    funext K
    simp only [matrixDensity, div_eq_mul_inv, mul_comm]
  rw [he] at h
  simpa only [matrixDensity, div_eq_mul_inv, smul_smul, mul_comm] using h

/-- Actual normalized logarithmic differential in an explicit Hermitian
direction, stated using Mathlib's Fréchet derivative operator. -/
theorem fderiv_log_matrixDensity_apply (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (H K : HermitianMatrix N) :
    fderiv ℝ (fun L => Real.log (matrixDensity s N hs L)) H K =
      (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
        HuaPickrellGeneratorBalance.densityScoreCandidate s (H : Matrix (Fin N) (Fin N) ℂ))).re := by
  rw [(hasFDerivAt_log_matrixDensity s N hs H).fderiv]
  rfl

/-- The actual entry-volume density differential is density times the
source score trace functional, with the paper's parameter range. -/
theorem fderiv_matrixDensity_apply (s : ℂ) (N : ℕ) (hs : (-1/2:ℝ)<s.re)
    (H K : HermitianMatrix N) :
    fderiv ℝ (matrixDensity s N hs) H K = matrixDensity s N hs H *
      (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ)*
        HuaPickrellGeneratorBalance.densityScoreCandidate s (H : Matrix (Fin N) (Fin N) ℂ))).re := by
  rw [(hasFDerivAt_matrixDensity s N hs H).fderiv, _root_.smul_apply, smul_eq_mul]
  rfl

end MatrixBougerol.HuaPickrellLogDensityDerivative
