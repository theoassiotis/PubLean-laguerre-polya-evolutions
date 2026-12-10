module

public import OrbitalBeta.Foundations.SwapDividedDifference
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Polynomial Dunkl operators for an arbitrary signed scalar parameter.
The explicit convention is pderiv_i + kappa * sum_j (1-swap_ij)/(X_i-X_j).
This generic algebra does not construct a Bessel eigensystem or identify a
joint orbital transform. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

/-- The generic signed-parameter Dunkl operator as an actual R-linear polynomial map.
The j=i summand is exactly zero by the divided-difference convention. -/
def dunklPolynomial (κ : R) (i : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (pderiv i).toLinearMap + κ • ∑ j : σ, swapDividedDifferenceLinear i j

lemma dunklPolynomial_apply (κ : R) (i : σ) (p : MvPolynomial σ R) :
    dunklPolynomial κ i p = pderiv i p+C κ*∑ j : σ, swapDividedDifference i j p := by
  simp [dunklPolynomial,swapDividedDifferenceLinear,MvPolynomial.smul_eq_C_mul]

@[simp] lemma dunklPolynomial_C (κ : R) (i : σ) (c : R) :
    dunklPolynomial κ i (C c) = 0 := by
  simp [dunklPolynomial_apply]

lemma dunklPolynomial_C_mul (κ : R) (i : σ) (c : R) (p : MvPolynomial σ R) :
    dunklPolynomial κ i (C c*p) = C c*dunklPolynomial κ i p := by
  simpa only [MvPolynomial.smul_eq_C_mul] using (dunklPolynomial κ i).map_smul c p

/-- Permuting variables permutes the operator index, with the same signed parameter. -/
lemma dunklPolynomial_rename (κ : R) (e : Equiv.Perm σ) (i : σ) (p : MvPolynomial σ R) :
    dunklPolynomial κ (e i) (rename e p) = rename e (dunklPolynomial κ i p) := by
  simp only [dunklPolynomial_apply, pderiv_rename e.injective, map_add, map_mul,
    rename_C, map_sum, swapDividedDifference_rename]
  rw [Equiv.sum_comp e (fun j => swapDividedDifference (e i) j (rename e p))]

lemma dunklPolynomial_rename_swap (κ : R) (i j k : σ) (p : MvPolynomial σ R) :
    dunklPolynomial κ i (rename (Equiv.swap j k) p) =
      rename (Equiv.swap j k) (dunklPolynomial κ (Equiv.swap j k i) p) := by
  simpa only [Equiv.swap_apply_self] using
    dunklPolynomial_rename κ (Equiv.swap j k) (Equiv.swap j k i) p

/-- Full reflection sum, including the identity term j=i. -/
def polynomialReflectionSum (i : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ j : σ, (rename (Equiv.swap i j)).toLinearMap

omit [IsDomain R] in
lemma polynomialReflectionSum_apply (i : σ) (p : MvPolynomial σ R) :
    polynomialReflectionSum i p = ∑ j : σ, rename (Equiv.swap i j) p := by
  simp [polynomialReflectionSum]

omit [Fintype σ] in
lemma swapDividedDifference_X_mul (i j k : σ) (p : MvPolynomial σ R) :
    swapDividedDifference i j (X k*p) = X k*swapDividedDifference i j p+
      if i = j then 0 else if k = i then rename (Equiv.swap i j) p else
        if k = j then -rename (Equiv.swap i j) p else 0 := by
  by_cases hij : i = j
  · subst j; simp
  · rw [mul_comm (X k) p, swapDividedDifference_mul, swapDividedDifference_X hij]
    by_cases hki : k = i
    · simp only [hij,hki,ite_false,ite_true,mul_one]
      ring
    · by_cases hkj : k = j
      · subst k
        simp only [hij,Ne.symm hij,ite_false,ite_true,mul_neg_one]
        ring
      · simp only [hij,hki,hkj,ite_false,mul_zero,add_zero]
        ring

/-- The off-diagonal coordinate commutator is minus kappa times the swap. -/
lemma dunklPolynomial_X_mul_of_ne (κ : R) {i k : σ} (hik : i ≠ k) (p : MvPolynomial σ R) :
    dunklPolynomial κ i (X k*p) = X k*dunklPolynomial κ i p-C κ*rename (Equiv.swap i k) p := by
  have he (j : σ) : swapDividedDifference i j (X k*p) =
      X k*swapDividedDifference i j p+
        (if j = k then -rename (Equiv.swap i k) p else 0) := by
    rw [swapDividedDifference_X_mul]
    by_cases hij : i = j
    · subst j
      simp [hik]
    · by_cases hjk : j = k
      · subst j
        simp [hik, Ne.symm hik]
      · simp [hij,Ne.symm hik,hjk,Ne.symm hjk]
  have hs : (∑ j : σ, swapDividedDifference i j (X k*p)) =
      X k*(∑ j : σ,swapDividedDifference i j p)-rename (Equiv.swap i k) p := by
    simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
    simp [sub_eq_add_neg]
  rw [dunklPolynomial_apply, dunklPolynomial_apply, pderiv_mul, pderiv_X,
    Pi.single_apply, ite_eq_right (Ne.symm hik), zero_mul, zero_add, hs]
  ring

/-- The diagonal coordinate commutator, with the identity reflection separated. -/
lemma dunklPolynomial_X_mul_self (κ : R) (i : σ) (p : MvPolynomial σ R) :
    dunklPolynomial κ i (X i*p) = X i*dunklPolynomial κ i p+
      C (1-κ)*p+C κ*polynomialReflectionSum i p := by
  have hf : (∑ j : σ, if i = j then (0 : MvPolynomial σ R) else rename (Equiv.swap i j) p)+p =
      polynomialReflectionSum i p := by
    rw [polynomialReflectionSum_apply]
    have he (j : σ) : (if i = j then (0 : MvPolynomial σ R) else rename (Equiv.swap i j) p)+
        (if i = j then p else 0) = rename (Equiv.swap i j) p := by
      by_cases hij : i = j
      · subst j; simp [Equiv.swap_self]
      · simp [hij]
    calc
      _ = ∑ j : σ, ((if i = j then (0 : MvPolynomial σ R) else rename (Equiv.swap i j) p)+
          (if i = j then p else 0)) := by simp only [Finset.sum_add_distrib]; simp
      _ = _ := Finset.sum_congr rfl fun j _ => he j
  have hs : (∑ j : σ, swapDividedDifference i j (X i*p)) =
      X i*(∑ j : σ,swapDividedDifference i j p)+polynomialReflectionSum i p-p := by
    simp_rw [swapDividedDifference_X_mul]
    simp only [ite_true,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [eq_sub_of_add_eq hf]
    ring
  rw [dunklPolynomial_apply, dunklPolynomial_apply, pderiv_mul, pderiv_X,
    Pi.single_apply, ite_eq_left rfl, one_mul, hs, map_sub, map_one]
  ring

/-- Commuting a Dunkl operator through a full reflection sum leaves one swap term. -/
lemma dunklPolynomial_reflectionSum_of_ne (κ : R) {i j : σ} (hij : i ≠ j)
    (p : MvPolynomial σ R) :
    dunklPolynomial κ j (polynomialReflectionSum i p) =
      polynomialReflectionSum i (dunklPolynomial κ j p)+
        rename (Equiv.swap i j) (dunklPolynomial κ i p-dunklPolynomial κ j p) := by
  have he (k : σ) : dunklPolynomial κ j (rename (Equiv.swap i k) p) =
      rename (Equiv.swap i k) (dunklPolynomial κ j p)+
        if k = j then rename (Equiv.swap i j) (dunklPolynomial κ i p-dunklPolynomial κ j p)
        else 0 := by
    rw [dunklPolynomial_rename_swap]
    by_cases hkj : k = j
    · subst k
      simp only [Equiv.swap_apply_right, ite_true, map_sub]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hkj)]
      simp [hkj]
  rw [polynomialReflectionSum_apply, map_sum]
  simp_rw [he, Finset.sum_add_distrib]
  simp [polynomialReflectionSum_apply]

/-- The commutator propagates through multiplication by its first coordinate. -/
lemma dunklPolynomial_comm_X_left (κ : R) {i j : σ} (hij : i ≠ j)
    (p : MvPolynomial σ R)
    (hp : dunklPolynomial κ i (dunklPolynomial κ j p) =
      dunklPolynomial κ j (dunklPolynomial κ i p)) :
    dunklPolynomial κ i (dunklPolynomial κ j (X i*p)) =
      dunklPolynomial κ j (dunklPolynomial κ i (X i*p)) := by
  rw [dunklPolynomial_X_mul_of_ne κ (Ne.symm hij),
    dunklPolynomial_X_mul_self, map_sub, dunklPolynomial_X_mul_self,
    dunklPolynomial_C_mul, dunklPolynomial_rename_swap, Equiv.swap_apply_right,
    Equiv.swap_comm j i]
  rw [map_add, map_add, dunklPolynomial_X_mul_of_ne κ (Ne.symm hij),
    dunklPolynomial_C_mul, dunklPolynomial_C_mul,
    dunklPolynomial_reflectionSum_of_ne κ hij, map_sub, hp]
  simp only [Equiv.swap_comm j i, map_sub]
  ring

/-- The commutator propagates through every coordinate. -/
lemma dunklPolynomial_comm_X (κ : R) (i j k : σ) (p : MvPolynomial σ R)
    (hp : dunklPolynomial κ i (dunklPolynomial κ j p) =
      dunklPolynomial κ j (dunklPolynomial κ i p)) :
    dunklPolynomial κ i (dunklPolynomial κ j (X k*p)) =
      dunklPolynomial κ j (dunklPolynomial κ i (X k*p)) := by
  by_cases hij : i = j
  · subst j; rfl
  by_cases hki : k = i
  · subst k; exact dunklPolynomial_comm_X_left κ hij p hp
  by_cases hkj : k = j
  · subst k; exact (dunklPolynomial_comm_X_left κ (Ne.symm hij) p hp.symm).symm
  rw [dunklPolynomial_X_mul_of_ne κ (Ne.symm hkj), map_sub,
    dunklPolynomial_X_mul_of_ne κ (Ne.symm hki), dunklPolynomial_C_mul,
    dunklPolynomial_X_mul_of_ne κ (Ne.symm hki), map_sub,
    dunklPolynomial_X_mul_of_ne κ (Ne.symm hkj), dunklPolynomial_C_mul,
    dunklPolynomial_rename_swap, dunklPolynomial_rename_swap,
    Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hki),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hkj), hp]
  ring

/-- Polynomial Dunkl operators commute for every scalar parameter in a commutative domain. -/
theorem dunklPolynomial_comm (κ : R) (i j : σ) (p : MvPolynomial σ R) :
    dunklPolynomial κ i (dunklPolynomial κ j p) =
      dunklPolynomial κ j (dunklPolynomial κ i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
      simpa only [mul_comm p (X k)] using dunklPolynomial_comm_X κ i j k p hp

/-- Pairwise commutativity as equality of actual linear endomorphism compositions. -/
theorem dunklPolynomial_comp_comm (κ : R) (i j : σ) :
    (dunklPolynomial κ i).comp (dunklPolynomial κ j) =
      (dunklPolynomial κ j).comp (dunklPolynomial κ i) := by
  apply LinearMap.ext
  intro p
  exact dunklPolynomial_comm κ i j p

end OrbitalBeta.Foundations
