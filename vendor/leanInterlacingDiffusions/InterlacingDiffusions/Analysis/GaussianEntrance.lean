module

public import InterlacingDiffusions.Analysis.GaussianVandermonde
public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Actual Gaussian polynomial integrals for entrance-law normalization. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped NNReal

namespace InterlacingDiffusions

/-- Every real polynomial is integrable under an actual Gaussian law. -/
theorem integrable_polynomial_gaussianReal (p : ℝ[X]) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ => p.eval t) (gaussianReal m v) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply integrable_finsetSum
  intro k hk
  exact (integrable_pow_gaussianReal m v k).const_mul (p.coeff k)

/-- Polynomial times Gaussian density is integrable against actual Lebesgue measure. -/
theorem integrable_polynomial_gaussianPDFReal (p : ℝ[X]) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun t : ℝ => p.eval t * gaussianPDFReal m v t) volume := by
  have hi := integrable_polynomial_gaussianReal p m v
  rw [gaussianReal_of_var_ne_zero m hv] at hi
  have hi' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hi
  simpa only [toReal_gaussianPDF, smul_eq_mul, mul_comm] using hi'

/-- Actual Vandermonde-square integrability under a Gaussian product law. -/
theorem integrable_vandermonde_sq_gaussian (n : ℕ) (v : ℝ≥0) :
    Integrable (fun y : Fin n → ℝ => vandermonde y ^ 2)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 v)) := by
  have h := integrable_andreief (gaussianReal 0 v)
    (fun i : Fin n => fun t : ℝ => t ^ i.val)
    (fun i : Fin n => fun t : ℝ => t ^ i.val)
    (fun i j => by
      simpa only [← pow_add] using integrable_pow_gaussianReal 0 v (i.val + j.val))
  have hdet (y : Fin n → ℝ) :
      (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simpa only [hdet, pow_two] using h

/-- Ordered Gaussian Vandermonde-square normalization reduces to the actual
Hankel moment determinant, with no assumed determinant evaluation. -/
theorem integral_vandermonde_sq_gaussian_eq_moment_det (n : ℕ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n, vandermonde y ^ 2
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      (Matrix.of (fun i j : Fin n => ∫ t : ℝ, t ^ (i.val + j.val) ∂gaussianReal 0 v)).det := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) hv
  have h := integral_ordered_andreief (gaussianReal 0 v)
    (fun i : Fin n => fun t : ℝ => t ^ i.val)
    (fun i : Fin n => fun t : ℝ => t ^ i.val)
    (fun i j => by
      simpa only [← pow_add] using integrable_pow_gaussianReal 0 v (i.val + j.val))
  have hdet (y : Fin n → ℝ) :
      (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simpa only [hdet, pow_two, ← pow_add] using h

/-- The derivative of the actual centered Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal_zero {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v)
      (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h := (((((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const
    (2 * (v : ℝ))).exp).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  convert h using 1
  · rfl
  · dsimp [gaussianPDFReal]
    simp only [sub_zero, pow_one, mul_one]
    field_simp

/-- Gaussian Stein identity for actual polynomial integrals. -/
theorem integral_gaussian_stein (p : ℝ[X]) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, x * p.eval x ∂gaussianReal 0 v) =
      (v : ℝ) * ∫ x : ℝ, p.derivative.eval x ∂gaussianReal 0 v := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hleft : Integrable (fun x : ℝ =>
      p.eval x * (-(x / (v : ℝ)) * gaussianPDFReal 0 v x)) volume := by
    convert integrable_polynomial_gaussianPDFReal
      (C (-(v : ℝ)⁻¹) * X * p) 0 hv using 1
    funext x
    simp only [eval_mul, eval_C, eval_X, div_eq_mul_inv]
    ring
  have hright : Integrable (fun x : ℝ => p.derivative.eval x * gaussianPDFReal 0 v x) volume :=
    integrable_polynomial_gaussianPDFReal p.derivative 0 hv
  have hbase := integrable_polynomial_gaussianPDFReal p 0 hv
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => p.eval x) (u' := fun x : ℝ => p.derivative.eval x)
    (v := gaussianPDFReal 0 v)
    (v' := fun x : ℝ => -(x / (v : ℝ)) * gaussianPDFReal 0 v x)
    (fun x _ => p.hasDerivAt x) (fun x _ => hasDerivAt_gaussianPDFReal_zero hv x)
    hleft hright hbase
  have hrearrange : (fun x : ℝ => p.eval x * (-(x / (v : ℝ)) * gaussianPDFReal 0 v x)) =
      (fun x : ℝ => -(v : ℝ)⁻¹ * (gaussianPDFReal 0 v x * (x * p.eval x))) := by
    funext x
    simp only [div_eq_mul_inv]
    ring
  rw [hrearrange, integral_const_mul] at hibp
  have hright_rearrange : (fun x : ℝ => p.derivative.eval x * gaussianPDFReal 0 v x) =
      (fun x : ℝ => gaussianPDFReal 0 v x * p.derivative.eval x) := by
    funext x
    ring
  rw [hright_rearrange] at hibp
  rw [integral_gaussianReal_eq_integral_smul hv,
    integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  field_simp at hibp ⊢
  linarith

/-- Monic Hermite polynomials with variance parameter `v`. -/
def varianceHermite (v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => X * varianceHermite v k - C v * (varianceHermite v k).derivative

theorem varianceHermite_monic_natDegree (v : ℝ) (k : ℕ) :
    (varianceHermite v k).Monic ∧ (varianceHermite v k).natDegree = k := by
  induction k with
  | zero => simp [varianceHermite]
  | succ k ih =>
    have hsmall : (C v * (varianceHermite v k).derivative).natDegree <
        (X * varianceHermite v k).natDegree := by
      rw [natDegree_X_mul ih.1.ne_zero]
      exact (natDegree_C_mul_le _ _).trans_lt
        (Nat.lt_succ_of_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))
    constructor
    · exact (monic_X.mul ih.1).sub_of_left (degree_lt_degree hsmall)
    · rw [varianceHermite, natDegree_sub_eq_left_of_natDegree_lt hsmall,
        natDegree_X_mul ih.1.ne_zero, ih.2]

private theorem gaussian_integrable_poly_mul (p q : ℝ[X]) (v : ℝ≥0) :
    Integrable (fun x : ℝ => p.eval x * q.eval x) (gaussianReal 0 v) := by
  simpa only [eval_mul] using integrable_polynomial_gaussianReal (p * q) 0 v

/-- The Gaussian creation operator is adjoint to variance times differentiation. -/
theorem integral_gaussian_creation (p q : ℝ[X]) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, (X * q - C (v : ℝ) * q.derivative).eval x * p.eval x ∂gaussianReal 0 v) =
      (v : ℝ) * ∫ x : ℝ, q.eval x * p.derivative.eval x ∂gaussianReal 0 v := by
  have hstein := integral_gaussian_stein (q * p) hv
  simp only [eval_mul, derivative_mul, eval_add] at hstein
  rw [integral_add (gaussian_integrable_poly_mul q.derivative p v)
    (gaussian_integrable_poly_mul q p.derivative v)] at hstein
  have hx : Integrable (fun x : ℝ => x * (q.eval x * p.eval x)) (gaussianReal 0 v) := by
    convert integrable_polynomial_gaussianReal (X * (q * p)) 0 v using 1
    funext x
    simp
  have hfun : (fun x : ℝ => (X * q - C (v : ℝ) * q.derivative).eval x * p.eval x) =
      (fun x : ℝ => x * (q.eval x * p.eval x) - (v : ℝ) * (q.derivative.eval x * p.eval x)) := by
    funext x
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    ring
  rw [hfun, integral_sub hx ((gaussian_integrable_poly_mul q.derivative p v).const_mul _),
    integral_const_mul]
  linarith

/-- Exact integration-by-parts formula for the variance-scaled Hermite polynomials. -/
theorem integral_varianceHermite_mul (k : ℕ) (p : ℝ[X]) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, (varianceHermite (v : ℝ) k).eval x * p.eval x ∂gaussianReal 0 v) =
      (v : ℝ) ^ k * ∫ x : ℝ, ((Polynomial.derivative^[k]) p).eval x ∂gaussianReal 0 v := by
  induction k generalizing p with
  | zero => simp [varianceHermite]
  | succ k ih =>
    rw [varianceHermite, integral_gaussian_creation p _ hv, ih p.derivative,
      Function.iterate_succ_apply, pow_succ]
    ring

/-- Lower powers are orthogonal to the corresponding Hermite polynomial. -/
theorem integral_varianceHermite_pow_of_lt (i j : ℕ) (hji : j < i)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, (varianceHermite (v : ℝ) i).eval x * x ^ j ∂gaussianReal 0 v) = 0 := by
  have h := integral_varianceHermite_mul i ((X : ℝ[X]) ^ j) hv
  have hd : Polynomial.derivative^[i] ((X : ℝ[X]) ^ j) = 0 :=
    iterate_derivative_eq_zero (by simpa using hji)
  simpa only [eval_pow, eval_X, hd, eval_zero, integral_zero, mul_zero] using h

/-- The diagonal mixed Hermite/monomial moment has the factorial factor. -/
theorem integral_varianceHermite_pow_self (i : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, (varianceHermite (v : ℝ) i).eval x * x ^ i ∂gaussianReal 0 v) =
      (i.factorial : ℝ) * (v : ℝ) ^ i := by
  have h := integral_varianceHermite_mul i ((X : ℝ[X]) ^ i) hv
  have hd : Polynomial.derivative^[i] ((X : ℝ[X]) ^ i) = (i.factorial : ℝ[X]) := by
    simpa using (iterate_derivative_X_sub_pow_self i (0 : ℝ))
  simpa [hd, mul_comm] using h

/-- The mixed Hermite/monomial Gaussian Gram determinant, including its
factorial factors, for every finite size. -/
theorem det_gaussian_hermite_monomial (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Matrix.of (fun i j : Fin n =>
      ∫ x : ℝ, (varianceHermite (v : ℝ) i.val).eval x * x ^ j.val
        ∂gaussianReal 0 v)).det =
      ∏ k : Fin n, (k.val.factorial : ℝ) * (v : ℝ) ^ k.val := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_congr rfl
    intro i hi
    exact integral_varianceHermite_pow_self i.val hv
  · intro i j hij
    exact integral_varianceHermite_pow_of_lt i.val j.val hij hv

/-- Evaluating the monic variance-scaled Hermite family gives exactly the
Vandermonde determinant. -/
theorem det_varianceHermite {n : ℕ} (v : ℝ) (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => (varianceHermite v i.val).eval (y j))).det =
      vandermonde y := by
  rw [← Matrix.det_transpose]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y
    (fun j : Fin n => varianceHermite v j.val)
    (fun j => (varianceHermite_monic_natDegree v j.val).2)
    (fun j => (varianceHermite_monic_natDegree v j.val).1)).symm

/-- Exact ordered Gaussian Vandermonde-square normalization in every size.
The factorial product is essential, already giving `2 * v^3` at size three. -/
theorem integral_vandermonde_sq_gaussian (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n, vandermonde y ^ 2
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      ∏ k : Fin n, (k.val.factorial : ℝ) * (v : ℝ) ^ k.val := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) hv
  have h := integral_ordered_andreief (gaussianReal 0 v)
    (fun i : Fin n => fun t : ℝ => (varianceHermite (v : ℝ) i.val).eval t)
    (fun j : Fin n => fun t : ℝ => t ^ j.val)
    (fun i j => by
      simpa only [eval_pow, eval_X] using
        gaussian_integrable_poly_mul (varianceHermite (v : ℝ) i.val) (X ^ j.val) v)
  have hmono (y : Fin n → ℝ) :
      (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simpa only [det_varianceHermite, hmono, pow_two, det_gaussian_hermite_monomial n hv] using h

/-- Evaluation of the actual Gaussian Hankel moment determinant. -/
theorem det_gaussian_hankel_moments (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Matrix.of (fun i j : Fin n => ∫ t : ℝ, t ^ (i.val + j.val) ∂gaussianReal 0 v)).det =
      ∏ k : Fin n, (k.val.factorial : ℝ) * (v : ℝ) ^ k.val :=
  (integral_vandermonde_sq_gaussian_eq_moment_det n hv).symm.trans
    (integral_vandermonde_sq_gaussian n hv)

end InterlacingDiffusions
