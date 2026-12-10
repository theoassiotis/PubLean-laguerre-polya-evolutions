module

public import OrbitalBeta.Foundations.DunklTaylorPolynomialAction
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Actual symmetric Dunkl polynomial commutators from the proved pairing,
and power-sum commutators with the actual radial polynomial operator.
No Weyl relation or link-intertwining assertion is assumed. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section Generic
variable {R : Type*} [CommRing R] [IsDomain R]

/-- A symmetric left factor has zero reflection term, giving this actual
Dunkl Leibniz rule in any commutative coefficient domain. -/
theorem dunklPolynomial_mul_left_of_isSymmetric (κ : R) (j : σ)
    (p : MvPolynomial σ R) (hp : p.IsSymmetric) (r : MvPolynomial σ R) :
    dunklPolynomial κ j (p*r) = p*dunklPolynomial κ j r+(pderiv j p)*r := by
  have hs (k : σ) : swapDividedDifference j k (p*r) = p*swapDividedDifference j k r := by
    rw [swapDividedDifference_mul,
      swapDividedDifference_eq_zero_of_swap_eq j k p (hp (Equiv.swap j k)),
      hp (Equiv.swap j k), zero_mul, zero_add]
  simp only [dunklPolynomial_apply, pderiv_mul]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  ring

/-- Every polynomial in the actual commuting operators commutes with each
individual actual Dunkl derivative. -/
theorem dunklAction_dunklPolynomial_comm (κ : R) (p : MvPolynomial σ R)
    (j : σ) (q : MvPolynomial σ R) :
    dunklAction κ p (dunklPolynomial κ j q) = dunklPolynomial κ j (dunklAction κ p q) := by
  rw [← dunklAction_X κ j, ← dunklAction_mul_apply,
    mul_comm p (X j), dunklAction_mul_apply]

omit [IsDomain R] in
/-- Exact ordinary derivative of the native power sum, including power zero. -/
theorem pderiv_psum (j : σ) (k : ℕ) :
    pderiv j (psum σ R k) = C (k : R)*(X j : MvPolynomial σ R)^(k-1) := by
  simp [psum, pderiv_X, Pi.single_apply, mul_ite]

end Generic

/-- The actual symmetric-polynomial commutator with coordinate multiplication.
Nonnegative real coupling is used only in the proved pairing nondegeneracy. -/
theorem dunklAction_X_mul_of_isSymmetric (κ : ℝ) (hκ : 0 ≤ κ)
    (p : MvPolynomial σ ℝ) (hp : p.IsSymmetric) (j : σ) (q : MvPolynomial σ ℝ) :
    dunklAction κ p (X j*q) =
      X j*dunklAction κ p q+dunklAction κ (pderiv j p) q := by
  have hpair (r : MvPolynomial σ ℝ) :
      dunklPairing κ r (dunklAction κ p (X j*q)) =
        dunklPairing κ r (X j*dunklAction κ p q+dunklAction κ (pderiv j p) q) := by
    calc
      _ = dunklPairing κ (r*p) (X j*q) := dunklPairing_dunklAction_right κ r p _
      _ = dunklPairing κ (dunklPolynomial κ j (r*p)) q := dunklPairing_X_mul_right κ j _ q
      _ = dunklPairing κ ((dunklPolynomial κ j r)*p+r*(pderiv j p)) q := by
        congr 1
        rw [mul_comm r p, dunklPolynomial_mul_left_of_isSymmetric κ j p hp r]
        ring
      _ = dunklPairing κ (dunklPolynomial κ j r) (dunklAction κ p q)+
          dunklPairing κ r (dunklAction κ (pderiv j p) q) := by
        rw [dunklPairing_add_left, ← dunklPairing_dunklAction_right,
          ← dunklPairing_dunklAction_right]
      _ = _ := by rw [dunklPairing_add_right, dunklPairing_X_mul_right]
  apply sub_eq_zero.mp
  apply dunklPairing_right_nondegenerate κ hκ
  intro r
  rw [dunklPairing_sub_right, hpair, sub_self]

/-- T_k is the ACTUAL sum of kth powers of the polynomial Dunkl endomorphisms. -/
def dunklPowerSumOperator (κ : ℝ) (k : ℕ) : Module.End ℝ (MvPolynomial σ ℝ) :=
  ∑ i : σ, (dunklPolynomial κ i)^k

theorem dunklPowerSumOperator_eq_action (κ : ℝ) (k : ℕ) :
    dunklPowerSumOperator (σ := σ) κ k = dunklAction κ (psum σ ℝ k) := by
  simp [dunklPowerSumOperator, psum]

/-- L is the actual linear operator sum_i X_i D_i². -/
def dunklRadialOperator (κ : ℝ) : Module.End ℝ (MvPolynomial σ ℝ) where
  toFun q := ∑ i : σ, X i*dunklPolynomial κ i (dunklPolynomial κ i q)
  map_add' p q := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul]
    simp_rw [dunklPolynomial_C_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp] theorem dunklRadialOperator_apply (κ : ℝ) (q : MvPolynomial σ ℝ) :
    dunklRadialOperator κ q = ∑ i : σ, X i*dunklPolynomial κ i (dunklPolynomial κ i q) := rfl

/-- Power-sum coordinate commutator, with a successor index to avoid any
negative exponent convention. -/
theorem dunklPowerSumOperator_succ_X_mul (κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℕ) (j : σ) (q : MvPolynomial σ ℝ) :
    dunklPowerSumOperator κ (k+1) (X j*q) =
      X j*dunklPowerSumOperator κ (k+1) q+
        ((k+1 : ℕ) : ℝ) • ((dunklPolynomial κ j)^k) q := by
  rw [dunklPowerSumOperator_eq_action,
    dunklAction_X_mul_of_isSymmetric κ hκ _ (psum_isSymmetric _ _ _) j q, pderiv_psum]
  simp only [Nat.add_sub_cancel, ← MvPolynomial.smul_eq_C_mul, map_smul,
    LinearMap.smul_apply, dunklAction_X_pow]

theorem dunklPowerSumOperator_dunklPolynomial_comm (κ : ℝ) (k : ℕ)
    (j : σ) (q : MvPolynomial σ ℝ) :
    dunklPowerSumOperator κ k (dunklPolynomial κ j q) =
      dunklPolynomial κ j (dunklPowerSumOperator κ k q) := by
  simp only [dunklPowerSumOperator_eq_action, dunklAction_dunklPolynomial_comm]

/-- The positive-index power-sum/radial commutator as an actual polynomial identity. -/
theorem dunklPowerSumOperator_succ_radial (κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℕ) (q : MvPolynomial σ ℝ) :
    dunklPowerSumOperator κ (k+1) (dunklRadialOperator κ q) =
      dunklRadialOperator κ (dunklPowerSumOperator κ (k+1) q)+
        ((k+1 : ℕ) : ℝ) • dunklPowerSumOperator κ (k+2) q := by
  have hpow (j : σ) : ((dunklPolynomial κ j)^k)
      (dunklPolynomial κ j (dunklPolynomial κ j q)) = ((dunklPolynomial κ j)^(k+2)) q := by
    rw [pow_add, pow_two]
    rfl
  have hs : (∑ j : σ, ((dunklPolynomial κ j)^k)
      (dunklPolynomial κ j (dunklPolynomial κ j q))) = dunklPowerSumOperator κ (k+2) q := by
    simp only [hpow, dunklPowerSumOperator, LinearMap.sum_apply]
  calc
    _ = ∑ j : σ, (X j*dunklPolynomial κ j
        (dunklPolynomial κ j (dunklPowerSumOperator κ (k+1) q))+
          ((k+1 : ℕ) : ℝ) • ((dunklPolynomial κ j)^k)
            (dunklPolynomial κ j (dunklPolynomial κ j q))) := by
      rw [dunklRadialOperator_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [dunklPowerSumOperator_succ_X_mul κ hκ k j,
        dunklPowerSumOperator_dunklPolynomial_comm, dunklPowerSumOperator_dunklPolynomial_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hs]
      rfl

/-- All natural indices, including k=0 and empty variable types. -/
theorem dunklPowerSumOperator_radial (κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℕ) (q : MvPolynomial σ ℝ) :
    dunklPowerSumOperator κ k (dunklRadialOperator κ q) =
      dunklRadialOperator κ (dunklPowerSumOperator κ k q)+
        (k : ℝ) • dunklPowerSumOperator κ (k+1) q := by
  cases k with
  | zero =>
    have hz (r : MvPolynomial σ ℝ) : dunklPowerSumOperator κ 0 r = (Fintype.card σ) • r := by
      simp only [dunklPowerSumOperator, pow_zero, Finset.sum_const, Finset.card_univ,
        LinearMap.smul_apply, Module.End.one_apply]
    rw [hz,hz,Nat.cast_zero,zero_smul,add_zero]
    exact (map_nsmul (dunklRadialOperator κ) (Fintype.card σ) q).symm
  | succ k => exact dunklPowerSumOperator_succ_radial κ hκ k q

/-- The actual endomorphism commutator [T_k,L]=k*T_(k+1). -/
theorem dunklPowerSumOperator_radial_commutator (κ : ℝ) (hκ : 0 ≤ κ) (k : ℕ) :
    (dunklPowerSumOperator (σ := σ) κ k).comp (dunklRadialOperator κ)-
      (dunklRadialOperator κ).comp (dunklPowerSumOperator κ k) =
        (k : ℝ) • dunklPowerSumOperator κ (k+1) := by
  apply LinearMap.ext
  intro q
  change dunklPowerSumOperator κ k (dunklRadialOperator κ q)-
    dunklRadialOperator κ (dunklPowerSumOperator κ k q) =
      (k : ℝ) • dunklPowerSumOperator κ (k+1) q
  rw [dunklPowerSumOperator_radial κ hκ k q]
  abel

end OrbitalBeta.Foundations
