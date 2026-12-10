module

public import LaguerreGeneral.Internal.CoefficientSecondOrder
public import LaguerreGeneral.Internal.CoefficientExpectationCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

lemma integrable_specialized_pderiv (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (i : Fin (n + 1)) :
    Integrable (fun y => MvPolynomial.eval x (MvPolynomial.pderiv i
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)))
      (dixonAndersonMeasureExpr n θ x) := by
  simpa only [MvPolynomial.pderiv_map, MvPolynomial.eval₂_eq_eval_map] using
    integrable_liftedPolynomial n θ hθ x hx (MvPolynomial.pderiv i P)

lemma integrable_specialized_second_pderiv (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (i j : Fin (n + 1)) :
    Integrable (fun y => MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P))))
      (dixonAndersonMeasureExpr n θ x) := by
  simpa only [MvPolynomial.pderiv_map, MvPolynomial.eval₂_eq_eval_map] using
    integrable_liftedPolynomial n θ hθ x hx (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))

lemma integral_specialized_pderiv (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (i : Fin (n + 1)) :
    (∫ y, MvPolynomial.eval x (MvPolynomial.pderiv i
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P))
        ∂dixonAndersonMeasureExpr n θ x) =
      MvPolynomial.eval x (MvPolynomial.pderiv i (coefficientExpectation n θ hθ P)) := by
  rw [← coefficientExpectation_pderiv]
  simpa only [MvPolynomial.pderiv_map, MvPolynomial.eval₂_eq_eval_map] using
    integral_liftedPolynomial_eq_eval_expectation n θ hθ (MvPolynomial.pderiv i P) x hx

lemma integral_specialized_second_pderiv (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (i j : Fin (n + 1)) :
    (∫ y, MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)))
        ∂dixonAndersonMeasureExpr n θ x) =
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j (coefficientExpectation n θ hθ P))) := by
  rw [← coefficientExpectation_second_pderiv]
  simpa only [MvPolynomial.pderiv_map, MvPolynomial.eval₂_eq_eval_map] using
    integral_liftedPolynomial_eq_eval_expectation n θ hθ (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) x hx

/-- Pointwise coefficients are held fixed; this differentiates finite lifted polynomials, not a density. -/
lemma integral_specialized_diagonal_operator (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (a b : Fin (n + 1) → ℝ) :
    (∫ y, (∑ i, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)))) +
      (∑ i, b i * MvPolynomial.eval x (MvPolynomial.pderiv i
        (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)))
          ∂dixonAndersonMeasureExpr n θ x) =
      (∑ i, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i
        (coefficientExpectation n θ hθ P)))) +
        (∑ i, b i * MvPolynomial.eval x (MvPolynomial.pderiv i (coefficientExpectation n θ hθ P))) := by
  have hi2 (i : Fin (n + 1)) := (integrable_specialized_second_pderiv n θ hθ x hx P i i).const_mul (a i)
  have hi1 (i : Fin (n + 1)) := (integrable_specialized_pderiv n θ hθ x hx P i).const_mul (b i)
  rw [integral_add (integrable_finsetSum Finset.univ (fun i _ => hi2 i))
    (integrable_finsetSum Finset.univ (fun i _ => hi1 i)),
    integral_finsetSum Finset.univ (fun i _ => hi2 i),
    integral_finsetSum Finset.univ (fun i _ => hi1 i)]
  simp only [integral_const_mul, integral_specialized_second_pderiv n θ hθ x hx,
    integral_specialized_pderiv n θ hθ x hx]

lemma integrable_specialized_diagonal_operator (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (a b : Fin (n + 1) → ℝ) :
    Integrable (fun y => (∑ i, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)))) +
      (∑ i, b i * MvPolynomial.eval x (MvPolynomial.pderiv i
        (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P))))
          (dixonAndersonMeasureExpr n θ x) := by
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    (integrable_specialized_second_pderiv n θ hθ x hx P i i).const_mul (a i))).add
      (integrable_finsetSum Finset.univ (fun i _ =>
        (integrable_specialized_pderiv n θ hθ x hx P i).const_mul (b i)))

lemma integral_specialized_b1 (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    (∫ y, b1Expr (n + 1)
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x
        ∂dixonAndersonMeasureExpr n θ x) =
      b1Expr (n + 1) (fun z => MvPolynomial.eval z (coefficientExpectation n θ hθ P)) x := by
  have h := integral_specialized_diagonal_operator n θ hθ x hx P (fun _ => 0) (fun _ => 1)
  simpa only [b1Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    zero_mul, one_mul, Finset.sum_const_zero, zero_add] using h

lemma integral_specialized_b2 (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    (∫ y, b2Expr (n + 1) θ
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x
        ∂dixonAndersonMeasureExpr n θ x) =
      b2Expr (n + 1) θ (fun z => MvPolynomial.eval z (coefficientExpectation n θ hθ P)) x := by
  have h := integral_specialized_diagonal_operator n θ hθ x hx P (x) (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j))
  simpa only [b2Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

lemma integral_specialized_b3 (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    (∫ y, b3Expr (n + 1)
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x
        ∂dixonAndersonMeasureExpr n θ x) =
      b3Expr (n + 1) (fun z => MvPolynomial.eval z (coefficientExpectation n θ hθ P)) x := by
  have h := integral_specialized_diagonal_operator n θ hθ x hx P (fun _ => 0) (x)
  simpa only [b3Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    zero_mul, Finset.sum_const_zero, zero_add] using h

lemma integral_specialized_jackDifferential (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    (∫ y, jackDifferentialExpr (n + 1) θ
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x
        ∂dixonAndersonMeasureExpr n θ x) =
      jackDifferentialExpr (n + 1) θ (fun z => MvPolynomial.eval z (coefficientExpectation n θ hθ P)) x := by
  have h := integral_specialized_diagonal_operator n θ hθ x hx P (fun i => x i ^ 2) (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j))
  simpa only [jackDifferentialExpr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

lemma integrable_specialized_operator_components (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    Integrable (fun y => b1Expr (n + 1)
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x)
      (dixonAndersonMeasureExpr n θ x) ∧
    Integrable (fun y => b2Expr (n + 1) θ
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x)
      (dixonAndersonMeasureExpr n θ x) ∧
    Integrable (fun y => b3Expr (n + 1)
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x)
      (dixonAndersonMeasureExpr n θ x) ∧
    Integrable (fun y => jackDifferentialExpr (n + 1) θ
      (fun z => MvPolynomial.eval z (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x)
      (dixonAndersonMeasureExpr n θ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := integrable_specialized_diagonal_operator n θ hθ x hx P (fun _ => 0) (fun _ => 1)
    simpa only [b1Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add] using h
  · have h := integrable_specialized_diagonal_operator n θ hθ x hx P (x) (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j))
    simpa only [b2Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
      Finset.mul_sum, Finset.sum_mul, mul_assoc] using h
  · have h := integrable_specialized_diagonal_operator n θ hθ x hx P (fun _ => 0) (x)
    simpa only [b3Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
      zero_mul, Finset.sum_const_zero, zero_add] using h
  · have h := integrable_specialized_diagonal_operator n θ hθ x hx P (fun i => x i ^ 2) (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j))
    simpa only [jackDifferentialExpr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
      Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

end LaguerreGeneral.Internal
