module

public import MatrixBougerol.HuaPickrellGeneratorBalanceCovariance
public import MatrixBougerol.HermitianResolventScore
public import MatrixBougerol.HermitianDeterminantPhaseDerivative
public import MatrixBougerol.Equation6TransitionKernel
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Intrinsic Hermitian frame and genuine covariance-field derivative for
compact-test integration by parts. These are analytic/algebraic helpers;
no stochastic or semigroup invariance conclusion is asserted. -/

@[expose] public section

open Matrix Set Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments MatrixBougerol.HuaPickrellGeneratorBalance

namespace MatrixBougerol.HuaPickrellInfinitesimalInvariance

noncomputable def projection (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] HermitianMatrix N :=
  { toFun := Equation6TransitionKernel.hermitianProjectionState
    map_add' A B := Subtype.ext (Equation6CoordinateLipschitz.projectionLinear.map_add A B)
    map_smul' r A := Subtype.ext (Equation6CoordinateLipschitz.projectionLinear.map_smul r A)
    cont := Equation6TransitionKernel.continuous_hermitianProjectionState N }

lemma projection_coe {N : ℕ} (H : HermitianMatrix N) :
    projection N (H : Matrix (Fin N) (Fin N) ℂ) = H :=
  Equation6TransitionKernel.hermitianProjectionState_eq H

noncomputable def frame {N : ℕ} (a : Fin N × Fin N × Bool) : HermitianMatrix N :=
  ⟨hermitianFrame a,(hermitianFrame_isHermitian a).isSelfAdjoint⟩

noncomputable def covarianceField {N : ℕ} (K X : HermitianMatrix N) : HermitianMatrix N :=
  projection N (covarianceOperator (X : Matrix (Fin N) (Fin N) ℂ) K)

noncomputable def covarianceFieldDerivative {N : ℕ} (K X : HermitianMatrix N) :
    HermitianMatrix N →L[ℝ] HermitianMatrix N :=
  (projection N).comp ((covarianceDerivative (X : Matrix (Fin N) (Fin N) ℂ) K).comp
    (HermitianDeterminantPhase.inclusion N))

/-- Actual intrinsic Fréchet derivative, obtained from the proved matrix
polynomial derivative by continuous linear inclusion and projection. -/
theorem hasFDerivAt_covarianceField {N : ℕ} (K X : HermitianMatrix N) :
    HasFDerivAt (covarianceField K) (covarianceFieldDerivative K X) X :=
  (projection N).hasFDerivAt.comp X
    ((hasFDerivAt_covarianceOperator (X : Matrix (Fin N) (Fin N) ℂ) K).comp X
      (HermitianDeterminantPhase.inclusion N).hasFDerivAt)

lemma contDiff_covarianceField {N : ℕ} (K : HermitianMatrix N) : ContDiff ℝ 1 (covarianceField K) := by
  unfold covarianceField covarianceOperator
  exact (projection N).contDiff.comp (((contDiff_const.add
    ((HermitianDeterminantPhase.inclusion N).contDiff.pow 2)).mul contDiff_const).add
    (contDiff_const.mul (contDiff_const.add ((HermitianDeterminantPhase.inclusion N).contDiff.pow 2))))

noncomputable def driftState {N : ℕ} (s : ℂ) (X : HermitianMatrix N) : HermitianMatrix N :=
  projection N (SDECoefficients.drift s X)

noncomputable def frameScore {N : ℕ} (s : ℂ) (X : HermitianMatrix N)
    (a : Fin N × Fin N × Bool) : ℝ :=
  (Matrix.trace (hermitianFrame a*densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ))).re

lemma covarianceOperator_sum {N : ℕ} {α : Type*} [Fintype α]
    (X : Matrix (Fin N) (Fin N) ℂ) (K : α → Matrix (Fin N) (Fin N) ℂ) :
    covarianceOperator X (∑ a, K a) = ∑ a, covarianceOperator X (K a) := by
  simp only [covarianceOperator, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib]

/-- The intrinsic derivative contraction plus actual score contraction is
twice the source drift. The frame is Parseval, not claimed orthonormal. -/
theorem intrinsic_generator_balance {N : ℕ} (s : ℂ) (X : HermitianMatrix N) :
    (1/2 : ℝ) • (∑ a : Fin N × Fin N × Bool, covarianceFieldDerivative (frame a) X (frame a)) +
    (1/2 : ℝ) • (∑ a : Fin N × Fin N × Bool, frameScore s X a • covarianceField (frame a) X) =
      driftState s X := by
  have hs := hermitianFrame_parseval (densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ))
    (HermitianResolventScore.densityScoreCandidate_isHermitian s _ X.isHermitian)
  have hc : (∑ a : Fin N × Fin N × Bool,
      frameScore s X a • covarianceOperator (X : Matrix (Fin N) (Fin N) ℂ) (hermitianFrame a)) =
      covarianceOperator (X : Matrix (Fin N) (Fin N) ℂ)
        (densityScoreCandidate s (X : Matrix (Fin N) (Fin N) ℂ)) := by
    simp_rw [← covarianceOperator_smul]
    rw [← covarianceOperator_sum]
    exact congrArg (covarianceOperator (X : Matrix (Fin N) (Fin N) ℂ)) hs
  have hb := congrArg (projection N) (source_drift_generator_balance s _ X.isHermitian)
  rw [map_add,map_smul,map_smul] at hb
  change (1/2 : ℝ) • projection N (covarianceFrameDivergence _) +
    (1/2 : ℝ) • projection N (covarianceOperator _ (densityScoreCandidate s _)) = _ at hb
  rw [← hc] at hb
  have he a : covarianceFieldDerivative (frame a) X (frame a) =
      projection N (covarianceDerivative (X : Matrix (Fin N) (Fin N) ℂ)
        (hermitianFrame a) (hermitianFrame a)) := rfl
  simp_rw [he]
  simpa only [covarianceFrameDivergence, map_sum, map_smul, frame, covarianceField, driftState] using hb

end MatrixBougerol.HuaPickrellInfinitesimalInvariance
