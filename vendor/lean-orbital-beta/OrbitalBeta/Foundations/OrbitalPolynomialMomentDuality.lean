module

public import OrbitalBeta.Foundations.OrbitalPolynomialMomentSeries
public import OrbitalBeta.Foundations.DunklPairingSymmetry
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Explicit real polynomial recovery of every symmetric homogeneous top-row
moment from the actual finite orbital diagonal vector. This is a polynomial
moment identity, not inversion for arbitrary top-row mixing measures. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

section Universal
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual degree-n exponential polynomial, with diagonal variables in
the coefficient ring and transform variables in the outer polynomial. -/
def ordinaryExponentialCoefficient (n : ℕ) : MvPolynomial σ (MvPolynomial σ ℝ) :=
  C (C ((n.factorial : ℝ)⁻¹)) *
    (∑ i : σ, C (X i : MvPolynomial σ ℝ) * (X i : MvPolynomial σ (MvPolynomial σ ℝ)))^n

/-- An explicit finite coefficient pairing, as an actual polynomial in d. -/
def polynomialPairingImage (κ : ℝ) (p : MvPolynomial σ ℝ)
    (q : MvPolynomial σ (MvPolynomial σ ℝ)) : MvPolynomial σ ℝ :=
  ∑ m ∈ q.support, C (dunklPairing κ p (monomial m 1)) * q.coeff m

/-- The requested explicit real polynomial `R_(κ,p,n)` in diagonal entries. -/
def orbitalMomentDualPolynomial (κ : ℝ) (p : MvPolynomial σ ℝ) (n : ℕ) : MvPolynomial σ ℝ :=
  polynomialPairingImage κ p (ordinaryExponentialCoefficient (σ := σ) n)

/-- The finite coefficient definition is exactly the actual Dunkl pairing
against the exponential coefficient polynomial specialized at d. -/
theorem eval_polynomialPairingImage (κ : ℝ) (p : MvPolynomial σ ℝ)
    (q : MvPolynomial σ (MvPolynomial σ ℝ)) (d : σ → ℝ) :
    eval d (polynomialPairingImage κ p q) = dunklPairing κ p (MvPolynomial.map (eval d) q) := by
  unfold polynomialPairingImage
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, dunklPairing_sum_right]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul, eval_C, map_monomial]
  have hmon (c : ℝ) : monomial m c = c • (monomial m 1 : MvPolynomial σ ℝ) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  conv_rhs => rw [hmon, dunklPairing_smul_right]
  exact mul_comm _ _

omit [DecidableEq σ] in
/-- Evaluation of the universal exponential polynomial has its literal
ordinary exponential coefficient, with no extra multinomial normalization. -/
theorem eval_map_ordinaryExponentialCoefficient (n : ℕ) (d v : σ → ℝ) :
    eval v (MvPolynomial.map (eval d) (ordinaryExponentialCoefficient (σ := σ) n)) =
      (∑ i, d i*v i)^n/(n.factorial : ℝ) := by
  simp only [ordinaryExponentialCoefficient, map_mul, map_C, eval_C, map_pow, map_sum,
    map_X, eval_X]
  ring

/-- Literal pairing interpretation of the constructed real moment inverse. -/
theorem eval_orbitalMomentDualPolynomial (κ : ℝ) (p : MvPolynomial σ ℝ) (n : ℕ) (d : σ → ℝ) :
    eval d (orbitalMomentDualPolynomial κ p n) =
      dunklPairing κ p (C ((n.factorial : ℝ)⁻¹) * (∑ i, C (d i)*X i)^n) := by
  rw [orbitalMomentDualPolynomial, eval_polynomialPairingImage]
  congr 1
  simp only [ordinaryExponentialCoefficient, map_mul, map_C, eval_C, map_pow, map_sum,
    map_X, eval_X]

end Universal

/-- Every actual polynomial of the finite diagonal vector is integrable. -/
theorem integrable_eval_prefixDiagonalVector (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (p : MvPolynomial (Fin (k+1)) ℝ) :
    Integrable (fun a => eval (prefixDiagonalVector k a) p) (orbitalBetaPrefix (.finite t) k b) :=
  integrable_continuous_orbitalBetaPrefix t k b _
    ((MvPolynomial.continuous_eval p).comp (continuous_prefixDiagonalVector k))

/-- Coefficientwise actual integration of a finite universal polynomial. -/
def orbitalCoefficientMomentPolynomial (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (q : MvPolynomial (Fin (k+1)) (MvPolynomial (Fin (k+1)) ℝ)) :
    MvPolynomial (Fin (k+1)) ℝ :=
  ∑ m ∈ q.support, monomial m
    (∫ a, eval (prefixDiagonalVector k a) (q.coeff m) ∂orbitalBetaPrefix (.finite t) k b)

theorem eval_orbitalCoefficientMomentPolynomial (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (q : MvPolynomial (Fin (k+1)) (MvPolynomial (Fin (k+1)) ℝ)) (v : Fin (k+1) → ℝ) :
    eval v (orbitalCoefficientMomentPolynomial t k b q) =
      ∫ a, eval v (MvPolynomial.map (eval (prefixDiagonalVector k a)) q)
        ∂orbitalBetaPrefix (.finite t) k b := by
  have he (a : OrbitalPrefix (k+1)) :
      eval v (MvPolynomial.map (eval (prefixDiagonalVector k a)) q) =
        ∑ m ∈ q.support, eval (prefixDiagonalVector k a) (q.coeff m) *
          eval v (monomial m (1 : ℝ)) := by
    conv_lhs => rw [q.as_sum]
    simp only [map_sum, map_monomial, eval_monomial, one_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun m _ =>
    (integrable_eval_prefixDiagonalVector t k b (q.coeff m)).mul_const _)]
  simp only [orbitalCoefficientMomentPolynomial, map_sum, eval_monomial, integral_mul_const, one_mul]

/-- Actual coefficientwise integration, including coefficients outside the
fixed finite support of the universal polynomial. -/
theorem coeff_orbitalCoefficientMomentPolynomial (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (q : MvPolynomial (Fin (k+1)) (MvPolynomial (Fin (k+1)) ℝ)) (m : Fin (k+1) →₀ ℕ) :
    (orbitalCoefficientMomentPolynomial t k b q).coeff m =
      ∫ a, eval (prefixDiagonalVector k a) (q.coeff m) ∂orbitalBetaPrefix (.finite t) k b := by
  classical
  by_cases hm : m ∈ q.support
  · simp [orbitalCoefficientMomentPolynomial, coeff_monomial, hm]
  · have hz : q.coeff m = 0 := notMem_support_iff.mp hm
    simp [orbitalCoefficientMomentPolynomial, coeff_monomial, hm, hz]

/-- The integrated ordinary exponential coefficient is the ACTUAL symmetric
Dunkl Taylor polynomial at the supplied weak top row. -/
theorem orbitalCoefficientMomentPolynomial_ordinaryExponentialCoefficient
    (t : PositiveTheta) (k : ℕ) (b : Row (k+1)) (n : ℕ) :
    orbitalCoefficientMomentPolynomial t k b (ordinaryExponentialCoefficient n) =
      symmetricDunklHomogeneousTaylor t.val t.property.le b.val n := by
  apply MvPolynomial.funext
  intro v
  rw [eval_orbitalCoefficientMomentPolynomial]
  simp_rw [eval_map_ordinaryExponentialCoefficient]
  have h := integral_diagonal_linearForm_pow_div_factorial t k b v n
  convert h using 1
  congr 1
  funext a
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Each actual homogeneous MGF coefficient equals the corresponding
constructed Bessel coefficient, with every degree and monomial included. -/
theorem integral_ordinaryExponentialCoefficient_coeff
    (t : PositiveTheta) (k : ℕ) (b : Row (k+1)) (n : ℕ) (m : Fin (k+1) →₀ ℕ) :
    (∫ a, (MvPolynomial.map (eval (prefixDiagonalVector k a))
      (ordinaryExponentialCoefficient n)).coeff m ∂orbitalBetaPrefix (.finite t) k b) =
      (symmetricDunklHomogeneousTaylor t.val t.property.le b.val n).coeff m := by
  simp only [coeff_map]
  rw [← coeff_orbitalCoefficientMomentPolynomial,
    orbitalCoefficientMomentPolynomial_ordinaryExponentialCoefficient]

/-- The explicit recovery polynomial is genuinely integrable under the actual
finite orbital law, independently of the later equality of its integral. -/
theorem integrable_orbitalMomentDualPolynomial (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (p : MvPolynomial (Fin (k+1)) ℝ) (n : ℕ) :
    Integrable (fun a => eval (prefixDiagonalVector k a) (orbitalMomentDualPolynomial t.val p n))
      (orbitalBetaPrefix (.finite t) k b) :=
  integrable_eval_prefixDiagonalVector t k b _

/-- Finite coefficient pairing commutes with the actual polynomial integrals. -/
theorem integral_eval_polynomialPairingImage (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (p : MvPolynomial (Fin (k+1)) ℝ)
    (q : MvPolynomial (Fin (k+1)) (MvPolynomial (Fin (k+1)) ℝ)) :
    (∫ a, eval (prefixDiagonalVector k a) (polynomialPairingImage t.val p q)
      ∂orbitalBetaPrefix (.finite t) k b) =
      dunklPairing t.val p (orbitalCoefficientMomentPolynomial t k b q) := by
  unfold polynomialPairingImage orbitalCoefficientMomentPolynomial
  simp only [map_sum, map_mul, eval_C]
  rw [integral_finsetSum _ (fun m _ =>
    (integrable_eval_prefixDiagonalVector t k b (q.coeff m)).const_mul _), dunklPairing_sum_right]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_const_mul]
  have hmon (c : ℝ) : monomial m c = c • (monomial m 1 : MvPolynomial (Fin (k+1)) ℝ) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  conv_rhs => rw [hmon, dunklPairing_smul_right]
  exact mul_comm _ _

/-- Actual finite orbital moment recovery for every real homogeneous symmetric
polynomial. Positive theta and all signed weak/tied upper rows are included. -/
theorem integral_orbitalMomentDualPolynomial (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (n : ℕ) (p : MvPolynomial (Fin (k+1)) ℝ) (hp : p.IsHomogeneous n) (hps : p.IsSymmetric) :
    (∫ a, eval (prefixDiagonalVector k a) (orbitalMomentDualPolynomial t.val p n)
      ∂orbitalBetaPrefix (.finite t) k b) = eval b.val p := by
  rw [orbitalMomentDualPolynomial, integral_eval_polynomialPairingImage,
    orbitalCoefficientMomentPolynomial_ordinaryExponentialCoefficient]
  exact dunklPairing_symmetricDunklHomogeneousTaylor t.val t.property.le b.val n p hp hps

end OrbitalBeta.Foundations
