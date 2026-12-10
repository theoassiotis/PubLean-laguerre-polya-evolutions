module

public import MatrixBougerol.Equation6BoundedDynkin

/-! Weighted derivative estimates bound actual transformed equation-(6)
noise coefficients on the intrinsic Hermitian state space. -/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal Matrix.Norms.L2Operator
open CauchyMoments LaguerreGeneral.Internal
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6CompactDynkin

namespace MatrixBougerol.Equation6WeightedDynkin

set_option backward.isDefEq.respectTransparency false in
theorem transformed_source_coefficient_bounded_of_weighted_derivative
    {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (D : ℝ) (hD : ∀ H, (1+‖H‖)^2*‖fderiv ℝ f H‖ ≤ D)
    (i a : Fin (Fintype.card (Fin N × Fin N × Bool))) :
    ∃ C : ℝ≥0, ∀ H : HermitianMatrix N,
      ‖vectorPartial (extendTest f) i (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) *
        flattenedDiffusion (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) i a‖ ≤ (C : ℝ) := by
  let K := projectionCoordinates N (Pi.single i 1)
  let A := ‖flattenMatrixLinear (n := Fin N)‖
  let G := (diffusionGrowth (n := Fin N) : ℝ)*(1+A)
  have hG : 0 ≤ G := mul_nonneg (diffusionGrowth (n := Fin N)).coe_nonneg
    (by dsimp [A]; positivity)
  have hDn : 0 ≤ D :=
    (mul_nonneg (sq_nonneg (1+‖(0 : HermitianMatrix N)‖))
      (fderiv ℝ f (0 : HermitianMatrix N)).opNorm_nonneg).trans (hD 0)
  refine ⟨⟨‖K‖*G*D, mul_nonneg (mul_nonneg (norm_nonneg K) hG) hDn⟩, fun H => ?_⟩
  have hF : ‖flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)‖ ≤ A*‖H‖ :=
    (flattenMatrixLinear (n := Fin N)).le_opNorm _
  have hσ : ‖flattenedDiffusion (flattenMatrixLinear
      (H : Matrix (Fin N) (Fin N) ℂ)) i a‖ ≤ G*(1+‖H‖) := by
    apply (flattenedDiffusion_growth _ i a).trans
    have hz : 1+‖flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)‖ ≤ (1+A)*(1+‖H‖) := by
      have hAn : 0 ≤ A := norm_nonneg _
      nlinarith only [hF,hAn,norm_nonneg H]
    exact (mul_le_mul_of_nonneg_left hz (diffusionGrowth (n := Fin N)).coe_nonneg).trans_eq
      (by dsimp [G]; ring)
  have hw : (1+‖H‖)*‖fderiv ℝ f H‖ ≤ D := by
    have hp : 1+‖H‖ ≤ (1+‖H‖)^2 := by
      nlinarith only [norm_nonneg H,sq_nonneg ‖H‖]
    exact (mul_le_mul_of_nonneg_right hp (fderiv ℝ f H).opNorm_nonneg).trans (hD H)
  rw [vectorPartial_extendTest_flatten f hf H i,norm_mul]
  calc
    _ ≤ (‖fderiv ℝ f H‖*‖K‖)*(G*(1+‖H‖)) :=
      mul_le_mul ((fderiv ℝ f H).le_opNorm K) hσ (norm_nonneg _)
        (mul_nonneg (fderiv ℝ f H).opNorm_nonneg (norm_nonneg K))
    _ = (‖K‖*G)*((1+‖H‖)*‖fderiv ℝ f H‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (mul_nonneg (norm_nonneg K) hG)

end MatrixBougerol.Equation6WeightedDynkin
