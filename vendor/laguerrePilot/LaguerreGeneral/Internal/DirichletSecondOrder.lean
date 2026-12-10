module

public import LaguerreGeneral.Internal.DirichletStein
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

lemma eulerPolynomial_mul (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ) :
    eulerPolynomial n (P * Q) = eulerPolynomial n P * Q + P * eulerPolynomial n Q := by
  unfold eulerPolynomial
  simp only [MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma eulerPolynomial_X (n : ℕ) (i : Fin n) :
    eulerPolynomial n (MvPolynomial.X i) = MvPolynomial.X i := by
  classical
  unfold eulerPolynomial
  simp only [MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A derivative tangent to the full-weight simplex, including its omitted coordinate. -/
noncomputable def weightPairDerivative (n : ℕ) (i j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.pderiv i P - MvPolynomial.pderiv j P

lemma weightPairDerivative_mul (n : ℕ) (i j : Fin (n + 1))
    (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    weightPairDerivative n i j (P * Q) =
      weightPairDerivative n i j P * Q + P * weightPairDerivative n i j Q := by
  simp only [weightPairDerivative, MvPolynomial.pderiv_mul]
  ring

/-- The exact pairwise Dirichlet divergence expression, with no boundary assertion. -/
noncomputable def dirichletPairSteinPolynomial (n : ℕ) (θ : ℝ) (i j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.X i * MvPolynomial.X j * weightPairDerivative n i j P -
    MvPolynomial.C θ * ((MvPolynomial.X i - MvPolynomial.X j) * P)

lemma dirichletPairStein_eq_difference (n : ℕ) (θ : ℝ) (i j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    dirichletPairSteinPolynomial n θ i j P =
      dirichletSteinPolynomial n θ i (MvPolynomial.X j * P) -
        dirichletSteinPolynomial n θ j (MvPolynomial.X i * P) := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [dirichletPairSteinPolynomial, weightPairDerivative, sub_self, mul_zero, zero_mul]
  · simp only [dirichletPairSteinPolynomial, weightPairDerivative, dirichletSteinPolynomial,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, hij, Ne.symm hij, ite_false,
      zero_mul, zero_add, eulerPolynomial_mul, eulerPolynomial_X]
    ring

/-- Pairwise polynomial integration by parts for the actual Dirichlet integral. -/
lemma simplexPolynomialExpectation_pairStein (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (i j : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (dirichletPairSteinPolynomial n θ i j P) = 0 := by
  rw [dirichletPairStein_eq_difference, map_sub,
    simplexPolynomialExpectation_stein, simplexPolynomialExpectation_stein, sub_self]

/-- The pairwise second-order Dirichlet operator, as a literal polynomial expression. -/
noncomputable def dirichletPairSecondOrderPolynomial (n : ℕ) (θ : ℝ) (i j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.X i * MvPolynomial.X j *
      weightPairDerivative n i j (weightPairDerivative n i j P) -
    MvPolynomial.C θ * ((MvPolynomial.X i - MvPolynomial.X j) * weightPairDerivative n i j P)

lemma simplexPolynomialExpectation_pairSecondOrder (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (i j : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (dirichletPairSecondOrderPolynomial n θ i j P) = 0 :=
  simplexPolynomialExpectation_pairStein n θ hθ i j (weightPairDerivative n i j P)

/-- Polynomial product identity underlying the second-order energy formula. -/
lemma dirichletPairStein_mul_pairDerivative (n : ℕ) (θ : ℝ) (i j : Fin (n + 1))
    (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    dirichletPairSteinPolynomial n θ i j (P * weightPairDerivative n i j Q) =
      P * dirichletPairSecondOrderPolynomial n θ i j Q +
        MvPolynomial.X i * MvPolynomial.X j *
          (weightPairDerivative n i j P * weightPairDerivative n i j Q) := by
  rw [dirichletPairSteinPolynomial, weightPairDerivative_mul]
  unfold dirichletPairSecondOrderPolynomial
  ring

/-- Actual Dirichlet integration by parts, retaining both test polynomials. -/
lemma simplexPolynomialExpectation_pair_energy (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (i j : Fin (n + 1)) (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (P * dirichletPairSecondOrderPolynomial n θ i j Q) =
      -simplexPolynomialExpectation n θ hθ (MvPolynomial.X i * MvPolynomial.X j *
        (weightPairDerivative n i j P * weightPairDerivative n i j Q)) := by
  have h := simplexPolynomialExpectation_pairStein n θ hθ i j
    (P * weightPairDerivative n i j Q)
  rw [dirichletPairStein_mul_pairDerivative, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The symmetric full-weight second-order operator. One half removes ordered-pair double counting. -/
noncomputable def dirichletSecondOrderPolynomial (n : ℕ) (θ : ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  (2 : ℝ)⁻¹ • ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    dirichletPairSecondOrderPolynomial n θ i j P

lemma simplexPolynomialExpectation_secondOrder (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (dirichletSecondOrderPolynomial n θ P) = 0 := by
  simp only [dirichletSecondOrderPolynomial, map_smul, map_sum,
    simplexPolynomialExpectation_pairSecondOrder, Finset.sum_const_zero, smul_zero]

lemma simplexPolynomialExpectation_secondOrder_energy (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (P * dirichletSecondOrderPolynomial n θ Q) =
      -(2 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        simplexPolynomialExpectation n θ hθ (MvPolynomial.X i * MvPolynomial.X j *
          (weightPairDerivative n i j P * weightPairDerivative n i j Q)) := by
  simp only [dirichletSecondOrderPolynomial, mul_smul_comm, Finset.mul_sum, map_smul,
    map_sum, simplexPolynomialExpectation_pair_energy, Finset.sum_neg_distrib, smul_eq_mul]
  ring_nf
  simp only [← Finset.sum_mul]

lemma simplexPolynomialExpectation_secondOrder_symmetric (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (P * dirichletSecondOrderPolynomial n θ Q) =
      simplexPolynomialExpectation n θ hθ (Q * dirichletSecondOrderPolynomial n θ P) := by
  rw [simplexPolynomialExpectation_secondOrder_energy, simplexPolynomialExpectation_secondOrder_energy]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (weightPairDerivative n i j P) (weightPairDerivative n i j Q)]

lemma simplexPolynomialExpectation_pair_energy_nonneg (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (i j : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    0 ≤ simplexPolynomialExpectation n θ hθ (MvPolynomial.X i * MvPolynomial.X j *
      (weightPairDerivative n i j P * weightPairDerivative n i j P)) := by
  change 0 ≤ ∫ u, MvPolynomial.eval (simplexWeights n u) _ ∂simplexMeasureExpr n θ
  apply integral_nonneg_of_ae
  filter_upwards [simplexMeasureExpr_ae_mem n θ] with u hu
  simp only [map_mul, MvPolynomial.eval_X]
  exact mul_nonneg (mul_nonneg (simplexWeights_pos n u hu i).le (simplexWeights_pos n u hu j).le)
    (mul_self_nonneg _)

/-- Dissipativity is for the actual integral, including every positive shape. -/
lemma simplexPolynomialExpectation_secondOrder_nonpos (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (P * dirichletSecondOrderPolynomial n θ P) ≤ 0 := by
  rw [simplexPolynomialExpectation_secondOrder_energy]
  apply mul_nonpos_of_nonpos_of_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => simplexPolynomialExpectation_pair_energy_nonneg n θ hθ i j P))

end LaguerreGeneral.Internal
