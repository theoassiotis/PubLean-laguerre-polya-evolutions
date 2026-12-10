module

public import MatrixBougerol.HuaPickrellStationaryTestExtension

/-! Literal polynomial growth estimates for the source covariance field. -/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.HuaPickrellGeneratorBalance

namespace MatrixBougerol.HuaPickrellStationaryTestExtension

set_option backward.isDefEq.respectTransparency false in
lemma norm_covarianceField_le (N : ℕ) (K X : HermitianMatrix N) :
    ‖covarianceField K X‖ ≤ 2*‖projection N‖*(1+‖(1 : Matrix (Fin N) (Fin N) ℂ)‖)*‖K‖*(1+‖X‖)^2 := by
  have hx : ‖(X : Matrix (Fin N) (Fin N) ℂ)‖ = ‖X‖ := rfl
  have hk : ‖(K : Matrix (Fin N) (Fin N) ℂ)‖ = ‖K‖ := rfl
  have hq : ‖(1 : Matrix (Fin N) (Fin N) ℂ)+(X : Matrix (Fin N) (Fin N) ℂ)^2‖ ≤ (1+‖(1 : Matrix (Fin N) (Fin N) ℂ)‖)*(1+‖X‖)^2 := by
    calc
      _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖+‖(X : Matrix (Fin N) (Fin N) ℂ)^2‖ := norm_add_le _ _
      _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖+‖X‖^2 := add_le_add le_rfl (by simpa only [pow_two,hx] using norm_mul_le (X : Matrix (Fin N) (Fin N) ℂ) X)
      _ ≤ (1+‖(1 : Matrix (Fin N) (Fin N) ℂ)‖)*(1+‖X‖)^2 := by
        nlinarith [norm_nonneg X, norm_nonneg (1 : Matrix (Fin N) (Fin N) ℂ), mul_nonneg (norm_nonneg (1 : Matrix (Fin N) (Fin N) ℂ)) (sq_nonneg ‖X‖)]
  calc
    _ ≤ ‖projection N‖*‖covarianceOperator (X : Matrix (Fin N) (Fin N) ℂ) K‖ := (projection N).le_opNorm _
    _ ≤ ‖projection N‖*(‖((1 : Matrix (Fin N) (Fin N) ℂ)+(X : Matrix (Fin N) (Fin N) ℂ)^2)*K‖+
        ‖(K : Matrix (Fin N) (Fin N) ℂ)*(1+(X : Matrix (Fin N) (Fin N) ℂ)^2)‖) := by
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ((projection N).opNorm_nonneg)
    _ ≤ ‖projection N‖*(((1+‖(1 : Matrix (Fin N) (Fin N) ℂ)‖)*(1+‖X‖)^2)*‖K‖+‖K‖*((1+‖(1 : Matrix (Fin N) (Fin N) ℂ)‖)*(1+‖X‖)^2)) := by
      apply mul_le_mul_of_nonneg_left _ ((projection N).opNorm_nonneg)
      apply add_le_add
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
lemma norm_covarianceFieldDerivative_apply_le (N : ℕ) (K X F : HermitianMatrix N) :
    ‖covarianceFieldDerivative K X F‖ ≤ 4*‖projection N‖*‖K‖*‖F‖*(1+‖X‖)^2 := by
  have hx : ‖(X : Matrix (Fin N) (Fin N) ℂ)‖ = ‖X‖ := rfl
  have hk : ‖(K : Matrix (Fin N) (Fin N) ℂ)‖ = ‖K‖ := rfl
  have hf : ‖(F : Matrix (Fin N) (Fin N) ℂ)‖ = ‖F‖ := rfl
  have hq : ‖(X : Matrix (Fin N) (Fin N) ℂ)*F+(F : Matrix (Fin N) (Fin N) ℂ)*X‖ ≤ 2*‖X‖*‖F‖ := by
    calc
      _ ≤ ‖(X : Matrix (Fin N) (Fin N) ℂ)*F‖+‖(F : Matrix (Fin N) (Fin N) ℂ)*X‖ := norm_add_le _ _
      _ ≤ ‖X‖*‖F‖+‖F‖*‖X‖ := by exact add_le_add (norm_mul_le (X : Matrix (Fin N) (Fin N) ℂ) F) (norm_mul_le (F : Matrix (Fin N) (Fin N) ℂ) X)
      _ = _ := by ring
  have ht : ‖covarianceDerivative (X : Matrix (Fin N) (Fin N) ℂ) K F‖ ≤ 4*‖X‖*‖K‖*‖F‖ := by
    change ‖((X : Matrix (Fin N) (Fin N) ℂ)*F+(F : Matrix (Fin N) (Fin N) ℂ)*X)*K+
      (K : Matrix (Fin N) (Fin N) ℂ)*(X*F+F*X)‖ ≤ _
    calc
      _ ≤ ‖((X : Matrix (Fin N) (Fin N) ℂ)*F+(F : Matrix (Fin N) (Fin N) ℂ)*X)*K‖+
          ‖(K : Matrix (Fin N) (Fin N) ℂ)*(X*F+F*X)‖ := norm_add_le _ _
      _ ≤ (2*‖X‖*‖F‖)*‖K‖+‖K‖*(2*‖X‖*‖F‖) := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ‖projection N‖*‖covarianceDerivative (X : Matrix (Fin N) (Fin N) ℂ) K F‖ := (projection N).le_opNorm _
    _ ≤ ‖projection N‖*(4*‖X‖*‖K‖*‖F‖) := mul_le_mul_of_nonneg_left ht ((projection N).opNorm_nonneg)
    _ ≤ ‖projection N‖*(4*(1+‖X‖)^2*‖K‖*‖F‖) := by
      have hxq : ‖X‖ ≤ (1+‖X‖)^2 := by nlinarith only [norm_nonneg X, sq_nonneg ‖X‖]
      gcongr
    _ = _ := by ring

end MatrixBougerol.HuaPickrellStationaryTestExtension
