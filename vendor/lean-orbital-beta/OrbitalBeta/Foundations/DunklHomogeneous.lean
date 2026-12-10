module

public import OrbitalBeta.Foundations.DunklPolynomial
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Exact homogeneous-degree lowering by the actual polynomial Dunkl operators.
The divided-difference proof projects the defining quotient identity to its
homogeneous component and cancels the nonzero linear denominator. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [DecidableEq σ]

omit [DecidableEq σ] in
lemma homogeneousComponent_monomial (n : ℕ) (d : σ →₀ ℕ) (c : R) :
    homogeneousComponent n (monomial d c) = if d.degree = n then monomial d c else 0 := by
  rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
  simp only [eq_comm]

omit [DecidableEq σ] in
/-- Multiplication by one variable shifts the exact homogeneous component by one. -/
lemma homogeneousComponent_X_mul (n : ℕ) (i : σ) (p : MvPolynomial σ R) :
    homogeneousComponent (n+1) (X i*p) = X i*homogeneousComponent n p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
      have hx : X i*monomial d c = monomial (Finsupp.single i 1+d) c := by
        simpa only [pow_one] using (monomial_single_add (n := i) (e := 1) (s := d) (a := c)).symm
      rw [hx, homogeneousComponent_monomial, homogeneousComponent_monomial]
      simp only [map_add, Finsupp.degree_single]
      by_cases hd : d.degree = n
      · simp [hd, hx, Nat.add_comm]
      · simp [hd, show 1+d.degree ≠ n+1 by omega]
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

variable [IsDomain R]

/-- The canonical swap quotient lowers homogeneous degree by one. -/
theorem swapDividedDifference_isHomogeneous (i j : σ) (n : ℕ)
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous (n+1)) :
    (swapDividedDifference i j p).IsHomogeneous n := by
  by_cases hij : i = j
  · subst j; simpa only [swapDividedDifference_self] using isHomogeneous_zero σ R n
  have hprod : (X i-X j)*homogeneousComponent n (swapDividedDifference i j p) =
      (X i-X j)*swapDividedDifference i j p := by
    rw [sub_mul, ← homogeneousComponent_X_mul, ← homogeneousComponent_X_mul,
      ← map_sub, ← sub_mul, mul_swapDividedDifference,
      homogeneousComponent_eq_self (hp.sub hp.rename_isHomogeneous)]
  have heq := mul_left_cancel₀ (X_sub_X_ne_zero hij) hprod
  rw [← heq]
  exact homogeneousComponent_isHomogeneous n _

/-- Homogeneous projection commutes with the canonical swap quotient, shifted by one. -/
theorem swapDividedDifference_homogeneousComponent (i j : σ) (n : ℕ)
    (p : MvPolynomial σ R) :
    swapDividedDifference i j (homogeneousComponent (n+1) p) =
      homogeneousComponent n (swapDividedDifference i j p) := by
  by_cases hij : i = j
  · subst j; simp
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [mul_swapDividedDifference, sub_mul, ← homogeneousComponent_X_mul,
    ← homogeneousComponent_X_mul, ← map_sub, ← sub_mul,
    mul_swapDividedDifference, map_sub, ← rename_homogeneousComponent]

variable [Fintype σ]

/-- The actual polynomial Dunkl operator maps degree n+1 to degree n. -/
theorem dunklPolynomial_isHomogeneous (κ : R) (i : σ) (n : ℕ)
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous (n+1)) :
    (dunklPolynomial κ i p).IsHomogeneous n := by
  rw [dunklPolynomial_apply]
  apply IsHomogeneous.add
  · simpa only [Nat.add_sub_cancel] using hp.pderiv (i := i)
  · apply IsHomogeneous.C_mul
    exact IsHomogeneous.sum _ _ n fun j _ => swapDividedDifference_isHomogeneous i j n p hp

/-- Degree-zero homogeneous polynomials are killed by every Dunkl operator. -/
theorem dunklPolynomial_eq_zero_of_isHomogeneous_zero (κ : R) (i : σ)
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous 0) : dunklPolynomial κ i p = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp, dunklPolynomial_C]

/-- Uniform predecessor-degree form, including homogeneous constants. -/
theorem dunklPolynomial_isHomogeneous_pred (κ : R) (i : σ) (n : ℕ)
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous n) :
    (dunklPolynomial κ i p).IsHomogeneous (n-1) := by
  cases n with
  | zero =>
      rw [dunklPolynomial_eq_zero_of_isHomogeneous_zero κ i p hp]
      exact isHomogeneous_zero σ R _
  | succ n => exact dunklPolynomial_isHomogeneous κ i n p hp

/-- Restriction of the actual Dunkl operator between exact homogeneous submodules. -/
def dunklHomogeneousLinear (κ : R) (i : σ) (n : ℕ) :
    homogeneousSubmodule σ R (n+1) →ₗ[R] homogeneousSubmodule σ R n where
  toFun p := ⟨dunklPolynomial κ i p, dunklPolynomial_isHomogeneous κ i n p p.property⟩
  map_add' p q := by apply Subtype.ext; exact (dunklPolynomial κ i).map_add p q
  map_smul' c p := by apply Subtype.ext; exact (dunklPolynomial κ i).map_smul c p

@[simp] lemma dunklHomogeneousLinear_apply (κ : R) (i : σ) (n : ℕ)
    (p : homogeneousSubmodule σ R (n+1)) :
    (dunklHomogeneousLinear κ i n p : MvPolynomial σ R) = dunklPolynomial κ i p := rfl

end OrbitalBeta.Foundations
