module

public import LaguerreGeneral.Internal.GeneratorIntegrability
import Mathlib.Tactic

public section

open MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

/-- All four source operator components are genuinely integrable under the
actual positive-shape Dixon–Anderson measure on the signed strict chamber. -/
lemma operator_components_polynomial_integrable (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Integrable (b1Expr n (fun y => MvPolynomial.eval y p)) (dixonAndersonMeasureExpr n θ x) ∧
      Integrable (b2Expr n θ (fun y => MvPolynomial.eval y p)) (dixonAndersonMeasureExpr n θ x) ∧
      Integrable (b3Expr n (fun y => MvPolynomial.eval y p)) (dixonAndersonMeasureExpr n θ x) ∧
      Integrable (jackDifferentialExpr n θ (fun y => MvPolynomial.eval y p)) (dixonAndersonMeasureExpr n θ x) := by
  let := dixonAnderson_probability_of_pos n θ hθ x hx
  obtain ⟨B, hB⟩ := exists_b2_polynomial n θ p hp
  obtain ⟨D, hD⟩ := exists_jackDifferential_polynomial n θ p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (polynomial_integrable_of_finite n θ x (b1Polynomial n p)).congr
    exact Filter.Eventually.of_forall (fun y => (b1Expr_polynomial_eval n p y).symm)
  · apply (polynomial_integrable_of_finite n θ x B).congr
    exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono (fun y hy => (hB y hy).symm)
  · apply (polynomial_integrable_of_finite n θ x (eulerPolynomial n p)).congr
    exact Filter.Eventually.of_forall (fun y => (b3Expr_polynomial_eval n p y).symm)
  · apply (polynomial_integrable_of_finite n θ x D).congr
    exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono (fun y hy => (hD y hy).symm)

lemma link_laguerre_decomposition (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x =
      2 * dixonAndersonLinkExpr n θ (b2Expr n θ (fun y => MvPolynomial.eval y p)) x +
        θ * d * dixonAndersonLinkExpr n θ (b1Expr n (fun y => MvPolynomial.eval y p)) x := by
  obtain ⟨h1, h2, _, _⟩ := operator_components_polynomial_integrable n θ hθ p hp x hx
  unfold dixonAndersonLinkExpr
  have heq : laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) =
      fun y => 2 * b2Expr n θ (fun z => MvPolynomial.eval z p) y +
        θ * d * b1Expr n (fun z => MvPolynomial.eval z p) y := by
    funext y
    exact LaguerreGeneral.laguerre_decomposition n d θ _ y
  rw [heq, integral_add (h2.const_mul 2) (h1.const_mul (θ * d)), integral_const_mul, integral_const_mul]

lemma link_jacobi_decomposition (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x =
      2 * dixonAndersonLinkExpr n θ (b2Expr n θ (fun y => MvPolynomial.eval y p)) x -
        2 * dixonAndersonLinkExpr n θ (jackDifferentialExpr n θ (fun y => MvPolynomial.eval y p)) x +
        2 * θ * a * dixonAndersonLinkExpr n θ (b1Expr n (fun y => MvPolynomial.eval y p)) x -
        2 * θ * (a + b) * dixonAndersonLinkExpr n θ (b3Expr n (fun y => MvPolynomial.eval y p)) x := by
  obtain ⟨h1, h2, h3, hD⟩ := operator_components_polynomial_integrable n θ hθ p hp x hx
  unfold dixonAndersonLinkExpr
  have heq : jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) =
      fun y => 2 * b2Expr n θ (fun z => MvPolynomial.eval z p) y -
        2 * jackDifferentialExpr n θ (fun z => MvPolynomial.eval z p) y +
        2 * θ * a * b1Expr n (fun z => MvPolynomial.eval z p) y -
        2 * θ * (a + b) * b3Expr n (fun z => MvPolynomial.eval z p) y := by
    funext y
    exact LaguerreGeneral.jacobi_decomposition n a b θ _ y
  have hsub := integral_sub ((h2.const_mul 2).sub (hD.const_mul 2) |>.add (h1.const_mul (2 * θ * a)))
    (h3.const_mul (2 * θ * (a + b)))
  have hadd := integral_add ((h2.const_mul 2).sub (hD.const_mul 2)) (h1.const_mul (2 * θ * a))
  have hsub' := integral_sub (h2.const_mul 2) (hD.const_mul 2)
  simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd hsub'
  rw [heq, hsub, hadd, hsub']
  simp only [integral_const_mul]

end LaguerreGeneral.Internal
