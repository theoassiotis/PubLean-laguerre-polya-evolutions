module

public import OrbitalBeta.Foundations.DunklPairing
public import OrbitalBeta.Foundations.DunklGradedPairing

/-! Permutation covariance, both coordinate adjoints, and symmetry of the actual
polynomial Dunkl pairing, for arbitrary scalar coupling in a commutative domain. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

@[simp] theorem dunklPairing_zero_left (κ : R) (q : MvPolynomial σ R) :
    dunklPairing κ 0 q = 0 := by simp [dunklPairing]

@[simp] theorem dunklPairing_C_left (κ c : R) (q : MvPolynomial σ R) :
    dunklPairing κ (C c) q = c*q.coeff 0 := by
  simp [dunklPairing, Algebra.algebraMap_eq_smul_one]

@[simp] theorem dunklPairing_C_right (κ c : R) (p : MvPolynomial σ R) :
    dunklPairing κ p (C c) = p.coeff 0*c := by
  induction p using MvPolynomial.induction_on with
  | C d => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i hp =>
      rw [mul_comm p (X i), dunklPairing_X_mul_left]
      simp [← constantCoeff_eq, dunklPolynomial_C]

lemma dunklPairing_sub_left (κ : R) (p q r : MvPolynomial σ R) :
    dunklPairing κ (p-q) r = dunklPairing κ p r-dunklPairing κ q r := by
  simp [dunklPairing, map_sub]

lemma dunklPairing_sub_right (κ : R) (p q r : MvPolynomial σ R) :
    dunklPairing κ p (q-r) = dunklPairing κ p q-dunklPairing κ p r := by
  simp [dunklPairing, map_sub]

lemma dunklPairing_C_mul_left (κ c : R) (p q : MvPolynomial σ R) :
    dunklPairing κ (C c*p) q = c*dunklPairing κ p q := by
  simpa only [MvPolynomial.smul_eq_C_mul] using dunklPairing_smul_left κ c p q

lemma dunklPairing_C_mul_right (κ c : R) (p q : MvPolynomial σ R) :
    dunklPairing κ p (C c*q) = c*dunklPairing κ p q := by
  simpa only [MvPolynomial.smul_eq_C_mul] using dunklPairing_smul_right κ c p q

/-- Simultaneous permutation of both arguments preserves the actual pairing. -/
theorem dunklPairing_rename (κ : R) (e : Equiv.Perm σ) (p q : MvPolynomial σ R) :
    dunklPairing κ (rename e p) (rename e q) = dunklPairing κ p q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => simp [← constantCoeff_eq]
  | add p r hp hr => simp only [map_add, dunklPairing_add_left, hp, hr]
  | mul_X p i hp =>
      rw [map_mul, rename_X, mul_comm (rename e p) (X (e i)),
        dunklPairing_X_mul_left, dunklPolynomial_rename, hp,
        mul_comm p (X i), dunklPairing_X_mul_left]

/-- A reflection is self-adjoint for the polynomial pairing. -/
theorem dunklPairing_rename_swap_right (κ : R) (i j : σ) (p q : MvPolynomial σ R) :
    dunklPairing κ p (rename (Equiv.swap i j) q) =
      dunklPairing κ (rename (Equiv.swap i j) p) q := by
  simpa only [rename_swap_involutive] using
    dunklPairing_rename κ (Equiv.swap i j) (rename (Equiv.swap i j) p) q

/-- The full reflection sum is self-adjoint, including its identity term. -/
theorem dunklPairing_reflectionSum_right (κ : R) (i : σ) (p q : MvPolynomial σ R) :
    dunklPairing κ p (polynomialReflectionSum i q) =
      dunklPairing κ (polynomialReflectionSum i p) q := by
  simp only [polynomialReflectionSum_apply, dunklPairing_sum_left, dunklPairing_sum_right,
    dunklPairing_rename_swap_right]

/-- Coordinate multiplication in the second argument is adjoint to the actual
Dunkl derivative in the first argument, at any scalar coupling. -/
theorem dunklPairing_X_mul_right (κ : R) (i : σ) (p q : MvPolynomial σ R) :
    dunklPairing κ p (X i*q) = dunklPairing κ (dunklPolynomial κ i p) q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => simp [← constantCoeff_eq]
  | add p r hp hr => simp only [dunklPairing_add_left, map_add, hp, hr]
  | mul_X p j hp =>
      rw [mul_comm p (X j), dunklPairing_X_mul_left]
      by_cases hji : j = i
      · subst j
        rw [dunklPolynomial_X_mul_self, dunklPolynomial_X_mul_self]
        simp only [dunklPairing_add_right, dunklPairing_add_left, dunklPairing_C_mul_right,
          dunklPairing_C_mul_left, dunklPairing_X_mul_left, hp,
          dunklPairing_reflectionSum_right]
      · rw [dunklPolynomial_X_mul_of_ne κ hji,
          dunklPolynomial_X_mul_of_ne κ (Ne.symm hji)]
        simp only [dunklPairing_sub_right, dunklPairing_sub_left, dunklPairing_C_mul_right,
          dunklPairing_C_mul_left, dunklPairing_X_mul_left, hp,
          dunklPairing_rename_swap_right, Equiv.swap_comm j i]

/-- The actual polynomial Dunkl pairing is symmetric for every scalar parameter. -/
theorem dunklPairing_symm (κ : R) (p q : MvPolynomial σ R) :
    dunklPairing κ p q = dunklPairing κ q p := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => simp [mul_comm]
  | add p r hp hr => simp only [dunklPairing_add_left, dunklPairing_add_right, hp, hr]
  | mul_X p i hp =>
      rw [mul_comm p (X i), dunklPairing_X_mul_left, hp, dunklPairing_X_mul_right]

end OrbitalBeta.Foundations
