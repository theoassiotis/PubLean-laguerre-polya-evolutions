module

public import LaguerreEvolution.Internal.PolynomialFrechetCalculus
public import LaguerreGeneral.Internal.DegreeLinearMaps
import Mathlib.Tactic

/-! Literal coefficients of source equation (2), with β=2θ. Their polynomial
Itô drift agrees with the frozen generator; the polynomial representative
identification explicitly requires distinct coordinates. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def jacobiItoDiffusion (z : ℝ) : ℝ := 2 * Real.sqrt (z * (1 - z))

noncomputable def jacobiItoDrift (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * θ * (a - (a + b) * x i +
    ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j))

lemma jacobiItoDiffusion_continuous : Continuous jacobiItoDiffusion :=
  continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))

lemma jacobiItoDiffusion_sq (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    jacobiItoDiffusion z ^ 2 = 4 * z * (1 - z) := by
  dsimp only [jacobiItoDiffusion]
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))]
  ring

lemma jacobiItoDiffusion_bound (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    ‖jacobiItoDiffusion z‖ ≤ 1 := by
  have hn : 0 ≤ jacobiItoDiffusion z := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  have hs := jacobiItoDiffusion_sq z hz
  nlinarith only [hs, sq_nonneg (2 * z - 1)]

lemma jacobi_polynomial_ito_drift (n : ℕ) (a b θ : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, vectorPartial (fun y => MvPolynomial.eval y p) i x * jacobiItoDrift n a b θ x i) +
      (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (fun y => MvPolynomial.eval y p) i i x * jacobiItoDiffusion (x i) ^ 2) =
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x := by
  have hs (i : Fin n) : jacobiItoDiffusion (x i) ^ 2 = 4 * x i * (1 - x i) :=
    jacobiItoDiffusion_sq (x i) ⟨hx.1 i, hx.2 i⟩
  simp only [vectorPartial_polynomial_eval, vectorSecondPartial_polynomial_eval, jacobiGeneratorExpr,
    partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval, jacobiItoDrift, hs,
    Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma jacobi_polynomial_ito_representative (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (hsep : Function.Injective x) :
    (∑ i, vectorPartial (fun y => MvPolynomial.eval y p) i x * jacobiItoDrift n a b θ x i) +
      (1 / 2 : ℝ) * (∑ i, vectorSecondPartial (fun y => MvPolynomial.eval y p) i i x * jacobiItoDiffusion (x i) ^ 2) =
        MvPolynomial.eval x (jacobiPolynomialRepresentative n a b θ p hp) :=
  (jacobi_polynomial_ito_drift n a b θ p x hx).trans
    ((jacobiPolynomialRepresentative_spec n a b θ p hp).2.2 x hsep)

end LaguerreGeneral.Internal
