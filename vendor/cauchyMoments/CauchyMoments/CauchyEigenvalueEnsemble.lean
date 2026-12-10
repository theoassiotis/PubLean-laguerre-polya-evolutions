/- The normalized labeled real Cauchy eigenvalue ensemble. -/
module
public import CauchyMoments.PseudoJacobiDensity
public import CauchyMoments.OrthogonalEnsemble
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The labeled real Cauchy eigenvalue ensemble

The density on `Fin N → ℝ` is the squared Vandermonde times the product
Cauchy weight, divided by its actual integral. Its one-point intensity is
the finite pseudo-Jacobi kernel, as witnessed by the linear-statistic
identity. The Hermitian-matrix pushforward is a separate source theorem.
-/

public section
noncomputable section
open Polynomial MeasureTheory Finset
namespace CauchyMoments

@[expose] def eigenvalueVandermonde {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j-x i)

@[expose] def cauchyEigenvalueNormalizer (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ :=
  (N.factorial:ℝ)*∏ j : Fin N, pseudoJacobiFiniteNorm s N hs j

@[expose] def cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s)
    (x : Fin N → ℝ) : ℝ :=
  (eigenvalueVandermonde x)^2*(∏ i : Fin N, cauchyWeight (s+(N:ℝ)) (x i)) /
    cauchyEigenvalueNormalizer s N hs

theorem cauchyEigenvalueNormalizer_pos (s : ℝ) (N : ℕ) (hs : 0<s) :
    0<cauchyEigenvalueNormalizer s N hs := by
  apply mul_pos
  · exact_mod_cast Nat.factorial_pos N
  · exact Finset.prod_pos (fun j _ => pseudoJacobiFiniteNorm_pos s N hs j)

theorem evaluationDeterminant_pseudoJacobi_eq_vandermonde (s : ℝ) (N : ℕ)
    (hs : 0<s) (x : Fin N → ℝ) :
    evaluationDeterminant (fun j y => (pseudoJacobiFinitePolynomial s N hs j).eval y) x =
      eigenvalueVandermonde x := by
  have he := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (pseudoJacobiFinitePolynomial s N hs)
    (natDegree_pseudoJacobiFinitePolynomial s N hs)
    (monic_pseudoJacobiFinitePolynomial s N hs)
  rw [Matrix.det_vandermonde] at he
  calc
    _ = (Matrix.of (fun i j : Fin N =>
      (pseudoJacobiFinitePolynomial s N hs j).eval (x i))).transpose.det := rfl
    _ = (Matrix.of (fun i j : Fin N =>
      (pseudoJacobiFinitePolynomial s N hs j).eval (x i))).det := Matrix.det_transpose _
    _ = _ := he.symm

theorem cauchyEigenvalueDensity_eq_det (s : ℝ) (N : ℕ) (hs : 0<s)
    (x : Fin N → ℝ) :
    cauchyEigenvalueDensity s N hs x =
      (evaluationDeterminant (fun j y => (pseudoJacobiFinitePolynomial s N hs j).eval y) x)^2 *
        (∏ i : Fin N, cauchyWeight (s+(N:ℝ)) (x i)) / cauchyEigenvalueNormalizer s N hs := by
  rw [evaluationDeterminant_pseudoJacobi_eq_vandermonde]
  rfl

theorem cauchyEigenvalueDensity_nonneg (s : ℝ) (N : ℕ) (hs : 0<s)
    (x : Fin N → ℝ) : 0≤cauchyEigenvalueDensity s N hs x := by
  apply div_nonneg
  · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun i _ => (cauchyWeight_pos _ _).le))
  · exact (cauchyEigenvalueNormalizer_pos s N hs).le

theorem integrable_pseudoJacobiFinite_pair (s : ℝ) (N : ℕ) (hs : 0<s) (i j : Fin N) :
    Integrable (fun x : ℝ => (pseudoJacobiFinitePolynomial s N hs i).eval x *
      (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x) := by
  exact integrable_pseudoJacobi_mul _ _ _ (pseudoJacobiFinite_L2 s N hs i)
    (pseudoJacobiFinite_L2 s N hs j)

theorem integral_pseudoJacobiFinite_pair (s : ℝ) (N : ℕ) (hs : 0<s) (i j : Fin N) :
    (∫ x : ℝ, (pseudoJacobiFinitePolynomial s N hs i).eval x *
      (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x) =
      if i=j then pseudoJacobiFiniteNorm s N hs i else 0 := by
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    simp only [pseudoJacobiFiniteNorm, pseudoJacobiNorm, cauchyPolynomialIntegral,
      pseudoJacobiFinitePolynomial, eval_mul]
  · simp only [hij, ite_false]
    exact integral_pseudoJacobi_mul _ _ _ (pseudoJacobiFinite_L2 s N hs i)
      (pseudoJacobiFinite_L2 s N hs j) (fun he => hij (Fin.ext he))

theorem integrable_cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    Integrable (cauchyEigenvalueDensity s N hs) := by
  change Integrable (fun x : Fin N → ℝ => cauchyEigenvalueDensity s N hs x)
  simp_rw [cauchyEigenvalueDensity_eq_det]
  exact (integrable_det_square_weight
    (fun j y => (pseudoJacobiFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) (integrable_pseudoJacobiFinite_pair s N hs)).div_const _

theorem integral_cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    (∫ x : Fin N → ℝ, cauchyEigenvalueDensity s N hs x)=1 := by
  simp_rw [cauchyEigenvalueDensity_eq_det]
  rw [integral_div, integral_det_square_weight
    (fun j y => (pseudoJacobiFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) (pseudoJacobiFiniteNorm s N hs)
    (integrable_pseudoJacobiFinite_pair s N hs) (integral_pseudoJacobiFinite_pair s N hs)]
  rw [Fintype.card_perm, Fintype.card_fin]
  exact div_self (cauchyEigenvalueNormalizer_pos s N hs).ne'

theorem integrable_statistic_cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : ℝ → ℝ)
    (hgint : ∀ i j : Fin N, Integrable (fun x : ℝ => g x*
      ((pseudoJacobiFinitePolynomial s N hs i).eval x *
        (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x))) :
    Integrable (fun x : Fin N → ℝ =>
      (∑ a : Fin N, g (x a))*cauchyEigenvalueDensity s N hs x) := by
  simp_rw [cauchyEigenvalueDensity_eq_det, ← mul_div_assoc]
  exact (integrable_statistic_det_square_weight
    (fun j y => (pseudoJacobiFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) g (integrable_pseudoJacobiFinite_pair s N hs) hgint).div_const _

theorem integral_statistic_cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s)
    (g : ℝ → ℝ)
    (hgint : ∀ i j : Fin N, Integrable (fun x : ℝ => g x*
      ((pseudoJacobiFinitePolynomial s N hs i).eval x *
        (pseudoJacobiFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x))) :
    (∫ x : Fin N → ℝ, (∑ a : Fin N, g (x a))*cauchyEigenvalueDensity s N hs x) =
      ∫ x : ℝ, g x*pseudoJacobiKernelDensity s N hs x := by
  have hn (i : Fin N) : pseudoJacobiFiniteNorm s N hs i ≠ 0 :=
    (pseudoJacobiFiniteNorm_pos s N hs i).ne'
  have hstat := integral_statistic_det_square_weight
    (fun j y => (pseudoJacobiFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) g (pseudoJacobiFiniteNorm s N hs) hn
    (integrable_pseudoJacobiFinite_pair s N hs) hgint (integral_pseudoJacobiFinite_pair s N hs)
  have hZ : ((Fintype.card (Equiv.Perm (Fin N)):ℝ)*
      ∏ i : Fin N, pseudoJacobiFiniteNorm s N hs i) = cauchyEigenvalueNormalizer s N hs := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hZ] at hstat
  have hk (x : ℝ) : g x*pseudoJacobiKernelDensity s N hs x =
      ∑ i : Fin N, (pseudoJacobiFiniteNorm s N hs i)⁻¹*
        (g x*((pseudoJacobiFinitePolynomial s N hs i).eval x *
          (pseudoJacobiFinitePolynomial s N hs i).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
    simp only [pseudoJacobiKernelDensity, pseudoJacobiKernelPolynomial,
      eval_finsetSum, eval_mul, eval_C, eval_pow]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [cauchyEigenvalueDensity_eq_det, ← mul_div_assoc]
  rw [integral_div, hstat]
  rw [mul_div_cancel_left₀ _ (cauchyEigenvalueNormalizer_pos s N hs).ne']
  simp_rw [hk]
  rw [integral_finsetSum _ (fun i _ => (hgint i i).const_mul _)]
  simp only [integral_const_mul, div_eq_mul_inv, mul_comm]

theorem integral_statistic_cauchyEigenvalueDensity_of_bounded (s : ℝ) (N : ℕ)
    (hs : 0<s) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g)
    (C : ℝ) (hbound : ∀ᵐ x, ‖g x‖≤C) :
    (∫ x : Fin N → ℝ, (∑ a : Fin N, g (x a))*cauchyEigenvalueDensity s N hs x) =
      ∫ x : ℝ, g x*pseudoJacobiKernelDensity s N hs x := by
  apply integral_statistic_cauchyEigenvalueDensity
  intro i j
  exact (integrable_pseudoJacobiFinite_pair s N hs i j).bdd_mul hg hbound

end CauchyMoments
end
