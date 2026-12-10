module

public import LaguerreGeneral.Internal.BivariateCoefficientExtraction
public import LaguerreGeneral.Internal.ResidueCharacteristicCovariance
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- The unsigned omitted-root entry as an ordinary auxiliary polynomial. -/
noncomputable def nodalGradientPolynomial {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (i j : Fin N) : Polynomial R :=
  if i = j then 0 else Lagrange.nodal ((Finset.univ.erase i).erase j) x

noncomputable def weightedNodalGradientPolynomial {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (i : Fin N) : Polynomial R :=
  ∑ j : Fin N, Polynomial.C (w j) * nodalGradientPolynomial N x i j

lemma eval_nodalGradientPolynomial {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (i j : Fin N) (z : R) :
    Polynomial.eval z (nodalGradientPolynomial N x i j) = nodalGradientEntry N x i j z := by
  by_cases h : i = j <;> simp only [nodalGradientPolynomial, nodalGradientEntry, h, ite_true, ite_false, Polynomial.eval_zero]

lemma eval_weightedNodalGradientPolynomial {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (i : Fin N) (z : R) :
    Polynomial.eval z (weightedNodalGradientPolynomial N x w i) = weightedNodalGradientValue N x w i z := by
  simp only [weightedNodalGradientPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
    eval_nodalGradientPolynomial, weightedNodalGradientValue]

noncomputable def nodalCovarianceBivariate {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (m : ℕ) : Polynomial (Polynomial R) :=
  ∑ i ∈ s, Polynomial.C (Polynomial.C (x i ^ m)) *
    separatedPolynomialProduct (Lagrange.nodal (s.erase i) x) (Lagrange.nodal (s.erase i) x)

noncomputable def weightedNodalCovarianceBivariate {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (m : ℕ) : Polynomial (Polynomial R) :=
  ∑ i : Fin N, Polynomial.C (Polynomial.C (x i ^ m)) *
    separatedPolynomialProduct (weightedNodalGradientPolynomial N x w i) (weightedNodalGradientPolynomial N x w i)

noncomputable def nodalPairCovarianceBivariate {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (K : Fin N → Fin N → R) : Polynomial (Polynomial R) :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    Polynomial.C (Polynomial.C (w i * w j * K i j)) *
      separatedPolynomialProduct (Lagrange.nodal ((Finset.univ.erase i).erase j) x)
        (Lagrange.nodal ((Finset.univ.erase i).erase j) x)

lemma evalEval_nodalCovarianceBivariate {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (m : ℕ) (z t : R) :
    Polynomial.evalEval z t (nodalCovarianceBivariate s x m) = nodalCovariance s x m z t := by
  simp only [nodalCovarianceBivariate, Polynomial.evalEval_finsetSum, Polynomial.evalEval_mul,
    Polynomial.evalEval_CC, evalEval_separatedPolynomialProduct, nodalCovariance, mul_assoc]

lemma evalEval_weightedNodalCovarianceBivariate {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (m : ℕ) (z t : R) :
    Polynomial.evalEval z t (weightedNodalCovarianceBivariate N x w m) = weightedNodalCovariance N x w m z t := by
  simp only [weightedNodalCovarianceBivariate, Polynomial.evalEval_finsetSum, Polynomial.evalEval_mul,
    Polynomial.evalEval_CC, evalEval_separatedPolynomialProduct, eval_weightedNodalGradientPolynomial,
    weightedNodalCovariance, mul_assoc]

lemma evalEval_nodalPairCovarianceBivariate {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (K : Fin N → Fin N → R) (z t : R) :
    Polynomial.evalEval z t (nodalPairCovarianceBivariate N x w K) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i * w j *
        (K i j * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) *
          Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
  simp only [nodalPairCovarianceBivariate, Polynomial.evalEval_finsetSum, Polynomial.evalEval_mul,
    Polynomial.evalEval_CC, evalEval_separatedPolynomialProduct, mul_assoc]

lemma nodalCovarianceBivariate_coeff {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (m k l : ℕ) :
    ((nodalCovarianceBivariate s x m).coeff l).coeff k =
      ∑ i ∈ s, x i ^ m * (Lagrange.nodal (s.erase i) x).coeff k * (Lagrange.nodal (s.erase i) x).coeff l := by
  simp only [nodalCovarianceBivariate, Polynomial.finsetSum_coeff, scaled_separatedPolynomialProduct_coeff]

lemma weightedNodalCovarianceBivariate_coeff {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (m k l : ℕ) :
    ((weightedNodalCovarianceBivariate N x w m).coeff l).coeff k =
      ∑ i : Fin N, x i ^ m * (weightedNodalGradientPolynomial N x w i).coeff k *
        (weightedNodalGradientPolynomial N x w i).coeff l := by
  simp only [weightedNodalCovarianceBivariate, Polynomial.finsetSum_coeff, scaled_separatedPolynomialProduct_coeff]

lemma nodalPairCovarianceBivariate_coeff {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (K : Fin N → Fin N → R) (k l : ℕ) :
    ((nodalPairCovarianceBivariate N x w K).coeff l).coeff k =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i * w j * K i j *
        (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff k *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff l := by
  simp only [nodalPairCovarianceBivariate, Polynomial.finsetSum_coeff, scaled_separatedPolynomialProduct_coeff, mul_assoc]

lemma residue_covariance_bivariate_one (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) :
    nodalCovarianceBivariate (Finset.univ : Finset (Fin n)) y 1 =
      weightedNodalCovarianceBivariate (n + 1) x (residueWeightExpr n x y) 1 +
        nodalPairCovarianceBivariate (n + 1) x (residueWeightExpr n x y) (fun i j => x i + x j) := by
  apply bivariate_eq_of_evalEval_eq
  intro z t
  simpa only [Polynomial.evalEval_add, evalEval_nodalCovarianceBivariate,
    evalEval_weightedNodalCovarianceBivariate, evalEval_nodalPairCovarianceBivariate] using
      residue_characteristic_covariance_one n x hx y z t

lemma residue_covariance_bivariate_two (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) :
    nodalCovarianceBivariate (Finset.univ : Finset (Fin n)) y 2 =
      weightedNodalCovarianceBivariate (n + 1) x (residueWeightExpr n x y) 2 +
        nodalPairCovarianceBivariate (n + 1) x (residueWeightExpr n x y) (fun i j => 2 * x i * x j) := by
  apply bivariate_eq_of_evalEval_eq
  intro z t
  simpa only [Polynomial.evalEval_add, evalEval_nodalCovarianceBivariate,
    evalEval_weightedNodalCovarianceBivariate, evalEval_nodalPairCovarianceBivariate] using
      residue_characteristic_covariance_two n x hx y z t

/-- Extracting both auxiliary coefficients gives the full characteristic covariance matrix identity. -/
lemma residue_covariance_coefficients_one (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (k l : ℕ) :
    (∑ a : Fin n, y a ^ 1 * (Lagrange.nodal (Finset.univ.erase a) y).coeff k *
      (Lagrange.nodal (Finset.univ.erase a) y).coeff l) =
    (∑ i : Fin (n + 1), x i ^ 1 *
      (weightedNodalGradientPolynomial (n + 1) x (residueWeightExpr n x y) i).coeff k *
        (weightedNodalGradientPolynomial (n + 1) x (residueWeightExpr n x y) i).coeff l) +
    ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      residueWeightExpr n x y i * residueWeightExpr n x y j * (x i + x j) *
        (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff k *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff l := by
  have h := congrArg (fun P : Polynomial (Polynomial ℝ) => (P.coeff l).coeff k)
    (residue_covariance_bivariate_one n x hx y)
  simpa only [Polynomial.coeff_add, nodalCovarianceBivariate_coeff,
    weightedNodalCovarianceBivariate_coeff, nodalPairCovarianceBivariate_coeff] using h

/-- Extracting both auxiliary coefficients gives the full characteristic covariance matrix identity. -/
lemma residue_covariance_coefficients_two (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (k l : ℕ) :
    (∑ a : Fin n, y a ^ 2 * (Lagrange.nodal (Finset.univ.erase a) y).coeff k *
      (Lagrange.nodal (Finset.univ.erase a) y).coeff l) =
    (∑ i : Fin (n + 1), x i ^ 2 *
      (weightedNodalGradientPolynomial (n + 1) x (residueWeightExpr n x y) i).coeff k *
        (weightedNodalGradientPolynomial (n + 1) x (residueWeightExpr n x y) i).coeff l) +
    ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      residueWeightExpr n x y i * residueWeightExpr n x y j * (2 * x i * x j) *
        (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff k *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff l := by
  have h := congrArg (fun P : Polynomial (Polynomial ℝ) => (P.coeff l).coeff k)
    (residue_covariance_bivariate_two n x hx y)
  simpa only [Polynomial.coeff_add, nodalCovarianceBivariate_coeff,
    weightedNodalCovarianceBivariate_coeff, nodalPairCovarianceBivariate_coeff] using h

end LaguerreGeneral.Internal
