/- The normalized labeled full-range real Cauchy eigenvalue ensemble. -/
module
public import CauchyMoments.GeneralizedCauchyDensity
public import CauchyMoments.OrthogonalEnsemble
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The labeled full-range real Cauchy eigenvalue ensemble

The density on `Fin N → ℝ` is the squared Vandermonde times the product
Cauchy weight, divided by its actual integral. Its one-point intensity is
the finite pseudo-Jacobi kernel, as witnessed by the linear-statistic
identity. The Hermitian-matrix pushforward is a separate source theorem.
-/

public section
noncomputable section
open Polynomial MeasureTheory Finset
namespace CauchyMoments

@[expose] def generalizedCauchyEigenvalueNormalizer (s : ℝ) (N : ℕ) (hs : -1/2<s) : ℝ :=
  (N.factorial:ℝ)*∏ j : Fin N, generalizedCauchyFiniteNorm s N hs j

@[expose] def generalizedCauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (x : Fin N → ℝ) : ℝ :=
  (eigenvalueVandermonde x)^2*(∏ i : Fin N, cauchyWeight (s+(N:ℝ)) (x i)) /
    generalizedCauchyEigenvalueNormalizer s N hs

theorem generalizedCauchyEigenvalueNormalizer_pos (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    0<generalizedCauchyEigenvalueNormalizer s N hs := by
  apply mul_pos
  · exact_mod_cast Nat.factorial_pos N
  · exact Finset.prod_pos (fun j _ => generalizedCauchyFiniteNorm_pos s N hs j)

theorem evaluationDeterminant_generalizedCauchy_eq_vandermonde (s : ℝ) (N : ℕ)
    (hs : -1/2<s) (x : Fin N → ℝ) :
    evaluationDeterminant (fun j y => (generalizedCauchyFinitePolynomial s N hs j).eval y) x =
      eigenvalueVandermonde x := by
  have he := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (generalizedCauchyFinitePolynomial s N hs)
    (natDegree_generalizedCauchyFinitePolynomial s N hs)
    (monic_generalizedCauchyFinitePolynomial s N hs)
  rw [Matrix.det_vandermonde] at he
  calc
    _ = (Matrix.of (fun i j : Fin N =>
      (generalizedCauchyFinitePolynomial s N hs j).eval (x i))).transpose.det := rfl
    _ = (Matrix.of (fun i j : Fin N =>
      (generalizedCauchyFinitePolynomial s N hs j).eval (x i))).det := Matrix.det_transpose _
    _ = _ := he.symm

theorem generalizedCauchyEigenvalueDensity_eq_det (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (x : Fin N → ℝ) :
    generalizedCauchyEigenvalueDensity s N hs x =
      (evaluationDeterminant (fun j y => (generalizedCauchyFinitePolynomial s N hs j).eval y) x)^2 *
        (∏ i : Fin N, cauchyWeight (s+(N:ℝ)) (x i)) / generalizedCauchyEigenvalueNormalizer s N hs := by
  rw [evaluationDeterminant_generalizedCauchy_eq_vandermonde]
  rfl

theorem generalizedCauchyEigenvalueDensity_nonneg (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (x : Fin N → ℝ) : 0≤generalizedCauchyEigenvalueDensity s N hs x := by
  apply div_nonneg
  · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun i _ => (cauchyWeight_pos _ _).le))
  · exact (generalizedCauchyEigenvalueNormalizer_pos s N hs).le

theorem integrable_generalizedCauchyFinite_pair (s : ℝ) (N : ℕ) (hs : -1/2<s) (i j : Fin N) :
    Integrable (fun x : ℝ => (generalizedCauchyFinitePolynomial s N hs i).eval x *
      (generalizedCauchyFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x) := by
  exact integrable_pseudoJacobi_mul _ _ _ (generalizedCauchyFinite_L2 s N hs i)
    (generalizedCauchyFinite_L2 s N hs j)

theorem integral_generalizedCauchyFinite_pair (s : ℝ) (N : ℕ) (hs : -1/2<s) (i j : Fin N) :
    (∫ x : ℝ, (generalizedCauchyFinitePolynomial s N hs i).eval x *
      (generalizedCauchyFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x) =
      if i=j then generalizedCauchyFiniteNorm s N hs i else 0 := by
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    simp only [generalizedCauchyFiniteNorm, pseudoJacobiNorm, cauchyPolynomialIntegral,
      generalizedCauchyFinitePolynomial, eval_mul]
  · simp only [hij, ite_false]
    exact integral_pseudoJacobi_mul _ _ _ (generalizedCauchyFinite_L2 s N hs i)
      (generalizedCauchyFinite_L2 s N hs j) (fun he => hij (Fin.ext he))

theorem integrable_generalizedCauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    Integrable (generalizedCauchyEigenvalueDensity s N hs) := by
  change Integrable (fun x : Fin N → ℝ => generalizedCauchyEigenvalueDensity s N hs x)
  simp_rw [generalizedCauchyEigenvalueDensity_eq_det]
  exact (integrable_det_square_weight
    (fun j y => (generalizedCauchyFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) (integrable_generalizedCauchyFinite_pair s N hs)).div_const _

theorem integral_generalizedCauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    (∫ x : Fin N → ℝ, generalizedCauchyEigenvalueDensity s N hs x)=1 := by
  simp_rw [generalizedCauchyEigenvalueDensity_eq_det]
  rw [integral_div, integral_det_square_weight
    (fun j y => (generalizedCauchyFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) (generalizedCauchyFiniteNorm s N hs)
    (integrable_generalizedCauchyFinite_pair s N hs) (integral_generalizedCauchyFinite_pair s N hs)]
  rw [Fintype.card_perm, Fintype.card_fin]
  exact div_self (generalizedCauchyEigenvalueNormalizer_pos s N hs).ne'

theorem integrable_statistic_generalizedCauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (g : ℝ → ℝ)
    (hgint : ∀ i j : Fin N, Integrable (fun x : ℝ => g x*
      ((generalizedCauchyFinitePolynomial s N hs i).eval x *
        (generalizedCauchyFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x))) :
    Integrable (fun x : Fin N → ℝ =>
      (∑ a : Fin N, g (x a))*generalizedCauchyEigenvalueDensity s N hs x) := by
  simp_rw [generalizedCauchyEigenvalueDensity_eq_det, ← mul_div_assoc]
  exact (integrable_statistic_det_square_weight
    (fun j y => (generalizedCauchyFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) g (integrable_generalizedCauchyFinite_pair s N hs) hgint).div_const _

theorem integral_statistic_generalizedCauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (g : ℝ → ℝ)
    (hgint : ∀ i j : Fin N, Integrable (fun x : ℝ => g x*
      ((generalizedCauchyFinitePolynomial s N hs i).eval x *
        (generalizedCauchyFinitePolynomial s N hs j).eval x*cauchyWeight (s+(N:ℝ)) x))) :
    (∫ x : Fin N → ℝ, (∑ a : Fin N, g (x a))*generalizedCauchyEigenvalueDensity s N hs x) =
      ∫ x : ℝ, g x*generalizedCauchyOnePointDensity s N hs x := by
  have hn (i : Fin N) : generalizedCauchyFiniteNorm s N hs i ≠ 0 :=
    (generalizedCauchyFiniteNorm_pos s N hs i).ne'
  have hstat := integral_statistic_det_square_weight
    (fun j y => (generalizedCauchyFinitePolynomial s N hs j).eval y)
    (cauchyWeight (s+(N:ℝ))) g (generalizedCauchyFiniteNorm s N hs) hn
    (integrable_generalizedCauchyFinite_pair s N hs) hgint (integral_generalizedCauchyFinite_pair s N hs)
  have hZ : ((Fintype.card (Equiv.Perm (Fin N)):ℝ)*
      ∏ i : Fin N, generalizedCauchyFiniteNorm s N hs i) = generalizedCauchyEigenvalueNormalizer s N hs := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hZ] at hstat
  have hk (x : ℝ) : g x*generalizedCauchyOnePointDensity s N hs x =
      ∑ i : Fin N, (generalizedCauchyFiniteNorm s N hs i)⁻¹*
        (g x*((generalizedCauchyFinitePolynomial s N hs i).eval x *
          (generalizedCauchyFinitePolynomial s N hs i).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
    simp only [generalizedCauchyOnePointDensity, generalizedCauchyKernelPolynomial,
      eval_finsetSum, eval_mul, eval_C, eval_pow]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [generalizedCauchyEigenvalueDensity_eq_det, ← mul_div_assoc]
  rw [integral_div, hstat]
  rw [mul_div_cancel_left₀ _ (generalizedCauchyEigenvalueNormalizer_pos s N hs).ne']
  simp_rw [hk]
  rw [integral_finsetSum _ (fun i _ => (hgint i i).const_mul _)]
  simp only [integral_const_mul, div_eq_mul_inv, mul_comm]

theorem integral_statistic_generalizedCauchyEigenvalueDensity_of_bounded (s : ℝ) (N : ℕ)
    (hs : -1/2<s) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g)
    (C : ℝ) (hbound : ∀ᵐ x, ‖g x‖≤C) :
    (∫ x : Fin N → ℝ, (∑ a : Fin N, g (x a))*generalizedCauchyEigenvalueDensity s N hs x) =
      ∫ x : ℝ, g x*generalizedCauchyOnePointDensity s N hs x := by
  apply integral_statistic_generalizedCauchyEigenvalueDensity
  intro i j
  exact (integrable_generalizedCauchyFinite_pair s N hs i j).bdd_mul hg hbound

/-- The full-range normalized Vandermonde law on labeled real eigenvalues. -/
@[expose] def generalizedCauchyEigenvalueMeasure (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    Measure (Fin N → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (generalizedCauchyEigenvalueDensity s N hs x))

instance generalizedCauchyEigenvalueMeasure_isProbabilityMeasure (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    IsProbabilityMeasure (generalizedCauchyEigenvalueMeasure s N hs) where
  measure_univ := by
    rw [generalizedCauchyEigenvalueMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
        (integrable_generalizedCauchyEigenvalueDensity s N hs)
        (Filter.Eventually.of_forall (generalizedCauchyEigenvalueDensity_nonneg s N hs)),
      integral_generalizedCauchyEigenvalueDensity]
    exact ENNReal.ofReal_one

theorem generalizedCauchyEigenvalueDensity_eq_positive (s : ℝ) (N : ℕ) (hs : 0<s) :
    generalizedCauchyEigenvalueDensity s N (by linarith)=cauchyEigenvalueDensity s N hs := rfl

end CauchyMoments
end
