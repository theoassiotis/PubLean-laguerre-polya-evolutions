module

public import LaguerreEvolution.Internal.JacobiDiffusionRegularity
public import LaguerreGeneral.Internal.DegreeLinearMaps
import Mathlib.Tactic

/-! Literal source equation (1), with β = 2θ. The identities below concern
the actual square-root diffusion and rational drift, including zero endpoints.
They do not assert existence of a diffusion or transition kernel. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def laguerreItoDiffusion (z : ℝ) : ℝ := 2 * Real.sqrt z

noncomputable def laguerreItoDrift (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  2 * θ * (d / 2 + ∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j))

lemma laguerreItoDiffusion_continuous : Continuous laguerreItoDiffusion :=
  continuous_const.mul Real.continuous_sqrt

lemma laguerreItoDiffusion_nonneg (z : ℝ) : 0 ≤ laguerreItoDiffusion z :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

lemma laguerreItoDiffusion_sq (z : ℝ) (hz : 0 ≤ z) :
    laguerreItoDiffusion z ^ 2 = 4 * z := by
  rw [laguerreItoDiffusion, mul_pow, Real.sq_sqrt hz]
  norm_num

lemma laguerreItoDiffusion_zero : laguerreItoDiffusion 0 = 0 := by
  simp [laguerreItoDiffusion]

lemma laguerreItoDiffusion_sub_sq_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (laguerreItoDiffusion x - laguerreItoDiffusion y) ^ 2 ≤ 4 * |x - y| := by
  have h := sqrt_sub_sq_le_abs_sub x y hx hy
  dsimp only [laguerreItoDiffusion]
  nlinarith

lemma laguerreItoDiffusion_bound (R z : ℝ) (_hz : 0 ≤ z) (hzR : z ≤ R) :
    ‖laguerreItoDiffusion z‖ ≤ 2 * Real.sqrt R := by
  rw [Real.norm_eq_abs, abs_of_nonneg (laguerreItoDiffusion_nonneg z)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hzR) (by norm_num)

lemma laguerreItoDrift_at_zero (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ)
    (i : Fin n) (hi : x i = 0) : laguerreItoDrift n d θ x i = θ * d := by
  simp only [laguerreItoDrift, hi, mul_zero, zero_div, Finset.sum_const_zero, add_zero]
  ring

lemma laguerreItoDrift_at_zero_nonneg (n : ℕ) (d θ : ℝ)
    (hd : 0 ≤ d) (hθ : 0 ≤ θ) (x : Fin n → ℝ) (i : Fin n)
    (hi : x i = 0) : 0 ≤ laguerreItoDrift n d θ x i := by
  rw [laguerreItoDrift_at_zero n d θ x i hi]
  exact mul_nonneg hθ hd

lemma laguerre_polynomial_ito_drift (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, vectorPartial (fun y => MvPolynomial.eval y p) i x * laguerreItoDrift n d θ x i) +
      (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (fun y => MvPolynomial.eval y p) i i x *
        laguerreItoDiffusion (x i) ^ 2) =
      laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x := by
  simp only [vectorPartial_polynomial_eval, vectorSecondPartial_polynomial_eval,
    laguerreGeneratorExpr, partialExpr_partialExpr_polynomial_eval,
    partialExpr_polynomial_eval, laguerreItoDrift,
    laguerreItoDiffusion_sq _ (hx _), Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma laguerre_polynomial_ito_representative (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsep : Function.Injective x) :
    (∑ i, vectorPartial (fun y => MvPolynomial.eval y p) i x * laguerreItoDrift n d θ x i) +
      (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (fun y => MvPolynomial.eval y p) i i x *
        laguerreItoDiffusion (x i) ^ 2) =
      MvPolynomial.eval x (laguerrePolynomialRepresentative n d θ p hp) :=
  (laguerre_polynomial_ito_drift n d θ p x hx).trans
    ((laguerrePolynomialRepresentative_spec n d θ p hp).2.2 x hsep)

end LaguerreGeneral.Internal
