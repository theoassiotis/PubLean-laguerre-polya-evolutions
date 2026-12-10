module

public import LaguerreGeneral.Internal.CharacteristicCoefficientCalculus
public import LaguerreGeneral.Internal.CharacteristicCovarianceCoefficients
public import LaguerreGeneral.Internal.RootPolynomialLift
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial MvPolynomial

namespace LaguerreGeneral.Internal

/-- The characteristic polynomial with upper-node variables and all full-weight variables kept distinct. -/
noncomputable def weightedVariableCharacteristic (n : ℕ) :
    Polynomial (MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :=
  weightedNodalPolynomial (n + 1) MvPolynomial.X (fun j => MvPolynomial.C (MvPolynomial.X j))

lemma omitted_variable_nodal_coeff {R : Type*} [CommRing R]
    (n k : ℕ) (hk : k ≤ n) (j : Fin (n + 1)) :
    (Lagrange.nodal (Finset.univ.erase j)
      (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)).coeff (n - k) =
        (-1 : MvPolynomial (Fin (n + 1)) R) ^ k * omittedElementaryPolynomial R n k j := by
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase j).card = n := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  simpa only [hcard, omittedElementaryPolynomial] using
    nodal_coeff_card_sub_ring (Finset.univ.erase j)
      (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) k (by simpa only [hcard] using hk)

lemma weightedVariableCharacteristic_coeff (n k : ℕ) (hk : k ≤ n) :
    (weightedVariableCharacteristic n).coeff (n - k) =
      (-1 : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) ^ k * weightedElementaryPolynomial n k := by
  simp only [weightedVariableCharacteristic, weightedNodalPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, omitted_variable_nodal_coeff n k hk, weightedElementaryPolynomial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma coefficientDerivation_partial_weightedVariableCharacteristic (n : ℕ) (i : Fin (n + 1)) :
    polynomialCoefficientDerivation (MvPolynomial.pderiv i) (weightedVariableCharacteristic n) =
      -weightedNodalGradientPolynomial (n + 1) MvPolynomial.X
        (fun j => MvPolynomial.C (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℝ)) i := by
  simp only [weightedVariableCharacteristic, weightedNodalPolynomial, map_sum, Derivation.leibniz,
    polynomialCoefficientDerivation_C, MvPolynomial.pderiv_C, Polynomial.C_0, smul_eq_mul, coefficientDerivation_partial_nodal, weightedNodalGradientPolynomial]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [nodalGradientPolynomial]
  · simp [nodalGradientPolynomial, hij, Finset.erase_right_comm]

lemma map_nodalGradientPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ℕ) (x : Fin N → R) (i j : Fin N) :
    Polynomial.map f (nodalGradientPolynomial N x i j) =
      nodalGradientPolynomial N (fun k => f (x k)) i j := by
  by_cases hij : i = j <;>
    simp only [nodalGradientPolynomial, hij, ite_true, ite_false, Polynomial.map_zero, map_nodal_ringHom]

lemma map_weightedNodalGradientPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ℕ) (x w : Fin N → R) (i : Fin N) :
    Polynomial.map f (weightedNodalGradientPolynomial N x w i) =
      weightedNodalGradientPolynomial N (fun k => f (x k)) (fun k => f (w k)) i := by
  simp only [weightedNodalGradientPolynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    map_nodalGradientPolynomial]

/-- The upper elementary-coordinate Jacobian is the signed coefficient of the actual weighted nodal gradient. -/
lemma eval₂_pderiv_weightedElementary_eq_nodal_coeff (n k : ℕ) (hk : k ≤ n)
    (x w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (-1 : ℝ) ^ k * MvPolynomial.eval₂ (MvPolynomial.eval w) x
      (MvPolynomial.pderiv i (weightedElementaryPolynomial n k)) =
        -(weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - k) := by
  have h := (polynomialCoefficientDerivation_coeff (MvPolynomial.pderiv i)
    (weightedVariableCharacteristic n) (n - k)).symm
  rw [weightedVariableCharacteristic_coeff n k hk,
    coefficientDerivation_partial_weightedVariableCharacteristic] at h
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero,
    neg_zero, mul_zero, smul_zero, add_zero, smul_eq_mul, Polynomial.coeff_neg] at h
  have he := congrArg (MvPolynomial.eval₂Hom (MvPolynomial.eval w) x) h
  simp only [map_mul, map_pow, map_neg, map_one] at he
  rw [← Polynomial.coeff_map, map_weightedNodalGradientPolynomial] at he
  simpa only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval_X, MvPolynomial.coe_eval₂Hom] using he

lemma partialExpr_weightedElementary_eq_nodal_coeff (n k : ℕ) (hk : k ≤ n)
    (x w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (-1 : ℝ) ^ k * partialExpr (n + 1) i
      (fun z => MvPolynomial.eval₂ (MvPolynomial.eval w) z (weightedElementaryPolynomial n k)) x =
        -(weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - k) := by
  simpa only [MvPolynomial.eval₂_eq_eval_map, partialExpr_polynomial_eval, MvPolynomial.pderiv_map] using
    eval₂_pderiv_weightedElementary_eq_nodal_coeff n k hk x w i

end LaguerreGeneral.Internal
