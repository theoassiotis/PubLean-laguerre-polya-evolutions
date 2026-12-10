module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- Mathlib's coefficientwise derivation transported back to the ordinary polynomial carrier. -/
noncomputable def polynomialCoefficientDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) : Derivation R (Polynomial A) (Polynomial A) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

lemma polynomialCoefficientDerivation_coeff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (p : Polynomial A) (k : ℕ) :
    Polynomial.coeff (polynomialCoefficientDerivation d p) k = d (Polynomial.coeff p k) := rfl

lemma polynomialCoefficientDerivation_C {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (a : A) :
    polynomialCoefficientDerivation d (Polynomial.C a) = Polynomial.C (d a) := by
  ext k
  by_cases hk : k = 0 <;>
    simp only [polynomialCoefficientDerivation_coeff, Polynomial.coeff_C, hk, ite_true, ite_false, map_zero]

lemma polynomialCoefficientDerivation_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) : polynomialCoefficientDerivation d Polynomial.X = 0 := by
  ext k
  simp only [polynomialCoefficientDerivation_coeff, Polynomial.coeff_X, apply_ite,
    Derivation.map_one_eq_zero, map_zero, ite_self, Polynomial.coeff_zero]

/-- The finite product rule for a derivation valued in its own coefficient ring. -/
lemma derivation_finset_prod {ι R A : Type*} [DecidableEq ι] [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (s : Finset ι) (f : ι → A) :
    d (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Derivation.map_one_eq_zero, Finset.sum_empty]
  | @insert a s ha hs =>
    rw [Finset.prod_insert ha, Derivation.leibniz, hs, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [smul_eq_mul]
    have hrest : (∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j) * d (f i)) =
        f a * ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * d (f i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
      rw [Finset.erase_insert_of_ne (Ne.symm hia), Finset.prod_insert (by
        exact fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [hrest]
    ring

end LaguerreGeneral.Internal
