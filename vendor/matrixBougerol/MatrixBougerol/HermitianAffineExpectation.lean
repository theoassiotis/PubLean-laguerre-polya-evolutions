module

public import MatrixBougerol.AffineExpectationDerivativesWeighted
public import MatrixBougerol.HuaPickrellInfinitesimalInvarianceFrame
public import Mathlib.Analysis.Normed.Operator.Mul

/-! The actual Hermitian conjugation map underlying the affine fixed-time
Bougerol law. Norms are the paper project's matrix operator norms. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments

namespace MatrixBougerol.HermitianAffineExpectation

open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.HermitianDeterminantPhase

noncomputable def conjugation (N : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) :
    HermitianMatrix N →L[ℝ] HermitianMatrix N :=
  (projection N).comp (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip Lᴴ).comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) L).comp (inclusion N)))

lemma conjugation_coe (N : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) (H : HermitianMatrix N) :
    (conjugation N L H : Matrix (Fin N) (Fin N) ℂ) = L * (H : Matrix (Fin N) (Fin N) ℂ) * Lᴴ := by
  change Equation6CoordinateLipschitz.hermitianProjection (L * (H : Matrix (Fin N) (Fin N) ℂ) * Lᴴ) = _
  exact Equation6CoordinateLipschitz.hermitianProjection_eq _
    (Matrix.isHermitian_mul_mul_conjTranspose L H.isHermitian)

lemma continuous_conjugation (N : ℕ) : Continuous (conjugation N) := by
  have hl : Continuous (fun L : Matrix (Fin N) (Fin N) ℂ =>
      ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) L) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).continuous
  have hr : Continuous (fun L : Matrix (Fin N) (Fin N) ℂ =>
      (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip Lᴴ) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip.continuous.comp continuous_star
  exact continuous_const.clm_comp (hr.clm_comp (hl.clm_comp continuous_const))

lemma norm_conjugation_le (N : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) :
    ‖conjugation N L‖ ≤ ‖L‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro H
  change ‖(conjugation N L H : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ‖L‖^2 * ‖H‖
  rw [conjugation_coe]
  have hn : ‖Lᴴ‖ = ‖L‖ := norm_star L
  calc
    _ ≤ (‖L‖ * ‖(H : Matrix (Fin N) (Fin N) ℂ)‖) * ‖Lᴴ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by rw [hn]; change ‖L‖ * ‖H‖ * ‖L‖ = _; ring

lemma conjugation_leftInverse (N : ℕ) (L J : Matrix (Fin N) (Fin N) ℂ)
    (hJL : J * L = 1) (H : HermitianMatrix N) :
    conjugation N J (conjugation N L H) = H := by
  apply Subtype.ext
  rw [conjugation_coe,conjugation_coe]
  calc
    J * (L * (H : Matrix (Fin N) (Fin N) ℂ) * Lᴴ) * Jᴴ =
      (J * L) * (H : Matrix (Fin N) (Fin N) ℂ) * (J * L)ᴴ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hJL]; simp

noncomputable def translation (N : ℕ) (F : Matrix (Fin N) (Fin N) ℂ) : HermitianMatrix N :=
  Equation6TransitionKernel.hermitianProjectionState F

lemma continuous_translation (N : ℕ) : Continuous (translation N) :=
  Equation6TransitionKernel.continuous_hermitianProjectionState N

lemma norm_translation_le (N : ℕ) (F : Matrix (Fin N) (Fin N) ℂ) :
    ‖translation N F‖ ≤ ‖F‖ := by
  change ‖(1/2 : ℝ) • (F + Fᴴ)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have hn : ‖Fᴴ‖ = ‖F‖ := norm_star F
  have h := norm_add_le F Fᴴ
  rw [hn] at h
  nlinarith only [h]

/-- The literal Hermitian-valued affine map in the source one-time law. -/
noncomputable def affineValue (N : ℕ) (L F : Matrix (Fin N) (Fin N) ℂ)
    (H : HermitianMatrix N) : HermitianMatrix N :=
  translation N (L * (H : Matrix (Fin N) (Fin N) ℂ) * Lᴴ + F)

lemma affineValue_eq (N : ℕ) (L F : Matrix (Fin N) (Fin N) ℂ) (H : HermitianMatrix N) :
    affineValue N L F H = conjugation N L H + translation N F := by
  change (projection N) (L * (H : Matrix (Fin N) (Fin N) ℂ) * Lᴴ + F) = _
  rw [map_add]
  congr 1

end MatrixBougerol.HermitianAffineExpectation
