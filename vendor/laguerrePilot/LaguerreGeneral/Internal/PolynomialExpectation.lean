module

public import LaguerreGeneral.Internal.DirichletMoments
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LaguerreGeneral.Internal

lemma eval_simplexWeights_monomial (n : ℕ) (u : Fin n → ℝ)
    (d : Fin (n + 1) →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval (simplexWeights n u) (MvPolynomial.monomial d c) =
      c * simplexMonomial n d u := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  rfl

lemma integrable_simplexPolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Integrable (fun u => MvPolynomial.eval (simplexWeights n u) p) (simplexMeasureExpr n θ) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp_rw [eval_simplexWeights_monomial]
    exact (integrable_simplexMonomial n θ hθ d).const_mul c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

/-- The actual simplex integral as a real linear functional on weight polynomials. -/
noncomputable def simplexPolynomialExpectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ u, MvPolynomial.eval (simplexWeights n u) p ∂simplexMeasureExpr n θ
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable_simplexPolynomial n θ hθ p) (integrable_simplexPolynomial n θ hθ q)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

lemma simplexPolynomialExpectation_monomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (d : Fin (n + 1) →₀ ℕ) (c : ℝ) :
    simplexPolynomialExpectation n θ hθ (MvPolynomial.monomial d c) =
      c * dirichletMomentExpr n θ d := by
  change (∫ u, MvPolynomial.eval (simplexWeights n u) (MvPolynomial.monomial d c)
    ∂simplexMeasureExpr n θ) = _
  simp_rw [eval_simplexWeights_monomial]
  rw [integral_const_mul, integral_simplexMonomial n θ hθ d]

/-- Apply that actual integral independently to each upper-coordinate coefficient.
This is a linear map, since expectation does not preserve multiplication. -/
noncomputable def coefficientExpectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ) →ₗ[ℝ]
      MvPolynomial (Fin (n + 1)) ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (simplexPolynomialExpectation n θ hθ) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma coefficientExpectation_coeff (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ))
    (d : Fin (n + 1) →₀ ℕ) :
    (coefficientExpectation n θ hθ P).coeff d =
      simplexPolynomialExpectation n θ hθ (P.coeff d) := by
  rfl

lemma coefficientExpectation_totalDegree_le (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    (coefficientExpectation n θ hθ P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro d hd
  apply Finset.le_sup (s := P.support) (f := fun s : Fin (n + 1) →₀ ℕ => s.sum (fun _ e => e))
  apply MvPolynomial.mem_support_iff.mpr
  intro hzero
  have hc := MvPolynomial.mem_support_iff.mp hd
  rw [coefficientExpectation_coeff, hzero, map_zero] at hc
  exact hc rfl

lemma coefficientExpectation_monomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (d : Fin (n + 1) →₀ ℕ) (c : MvPolynomial (Fin (n + 1)) ℝ) :
    coefficientExpectation n θ hθ (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d (simplexPolynomialExpectation n θ hθ c) := by
  ext s
  rw [coefficientExpectation_coeff]
  by_cases h : d = s
  · subst s
    simp only [MvPolynomial.coeff_monomial, ite_true]
  · simp only [MvPolynomial.coeff_monomial, h, ite_false, map_zero]

/-- Real upper-coordinate evaluation commutes with coefficientwise expectation. -/
lemma eval_coefficientExpectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ))
    (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval x (coefficientExpectation n θ hθ P) =
      simplexPolynomialExpectation n θ hθ (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [coefficientExpectation_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod : d.prod (fun i k => (MvPolynomial.C (x i) : MvPolynomial (Fin (n + 1)) ℝ) ^ k) =
        MvPolynomial.C (d.prod (fun i k => (x i) ^ k)) := by
      simp only [Finsupp.prod, ← map_pow, ← map_prod]
    rw [hprod, mul_comm c, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]

lemma eval_specialize_upper (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ))
    (x w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval w (MvPolynomial.eval (fun i => MvPolynomial.C (x i)) P) =
      MvPolynomial.eval₂ (MvPolynomial.eval w) x P := by
  change MvPolynomial.eval w (MvPolynomial.eval₂ (RingHom.id _) (fun i => MvPolynomial.C (x i)) P) = _
  rw [MvPolynomial.eval_eval₂]
  simp only [RingHom.comp_id, MvPolynomial.eval_C]

end LaguerreGeneral.Internal
