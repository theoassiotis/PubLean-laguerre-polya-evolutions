module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LaguerrePolyaEvolutions

/-- The canonical exponential law of rate one. -/
noncomputable def expOne : Measure ℝ := expMeasure 1

instance : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure zero_lt_one

private lemma expOne_density (x : ℝ) :
    gammaPDF 1 1 x = ENNReal.ofReal ((Ici (0 : ℝ)).indicator (fun x => Real.exp (-x)) x) := by
  simp [gammaPDF, gammaPDFReal, Real.Gamma_one, Set.indicator_apply]

lemma expOne_nonneg_ae : ∀ᵐ x ∂expOne, 0 ≤ x := by
  change ∀ᵐ x ∂volume.withDensity (gammaPDF 1 1), 0 ≤ x
  rw [ae_withDensity_iff (by unfold gammaPDF; fun_prop)]
  exact Filter.Eventually.of_forall fun x hx => by
    by_contra hn
    exact hx (gammaPDF_of_neg (lt_of_not_ge hn))

/-- Integration against the rate-one exponential law is a weighted half-line integral. -/
lemma expOne_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f x ∂expOne = ∫ x in Ioi 0, Real.exp (-x) • f x := by
  change ∫ x, f x ∂volume.withDensity (gammaPDF 1 1) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := gammaPDF 1 1) (by unfold gammaPDF; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : (fun x => (gammaPDF 1 1 x).toReal • f x) =
      (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) • f x) := by
    funext x
    rw [expOne_density]
    by_cases hx : 0 ≤ x <;> simp [hx, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [h, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

lemma expOne_integrable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Integrable f expOne ↔ IntegrableOn (fun x => Real.exp (-x) • f x) (Ioi 0) := by
  change Integrable f (volume.withDensity (gammaPDF 1 1)) ↔ _
  rw [integrable_withDensity_iff_integrable_smul'
    (f := gammaPDF 1 1) (by unfold gammaPDF; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : (fun x => (gammaPDF 1 1 x).toReal • f x) =
      (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) • f x) := by
    funext x
    rw [expOne_density]
    by_cases hx : 0 ≤ x <;> simp [hx, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [h, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]

lemma expOne_integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) expOne := by
  rw [expOne_integrable_iff]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n : ℝ)) (p := (1 : ℝ)) (b := (1 : ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) zero_lt_one zero_lt_one
  simpa [Real.rpow_natCast, mul_comm] using h

lemma expOne_integrable_id : Integrable (fun x : ℝ => x) expOne := by
  simpa using expOne_integrable_pow 1

lemma expOne_integrable_sq : Integrable (fun x : ℝ => x ^ 2) expOne := expOne_integrable_pow 2

lemma expOne_mean : ∫ x, x ∂expOne = 1 := by
  rw [expOne_integral]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := (1 : ℝ))
    (by norm_num) zero_lt_one
  norm_num [Real.Gamma_nat_eq_factorial, mul_comm] at h ⊢
  exact h

lemma expOne_second_moment : ∫ x, x ^ 2 ∂expOne = 2 := by
  rw [expOne_integral]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 : ℝ)) (r := (1 : ℝ))
    (by norm_num) zero_lt_one
  have hg : Real.Gamma 3 = 2 := by
    norm_num
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num, one_div_one,
    Real.one_rpow, one_mul, hg, mul_one, neg_mul] at h
  simpa only [Real.rpow_two, smul_eq_mul, mul_comm] using h

lemma expOne_integrable_centered : Integrable (fun x : ℝ => x - 1) expOne :=
  expOne_integrable_id.sub (integrable_const 1)

lemma expOne_centered_mean : ∫ x, x - 1 ∂expOne = 0 := by
  rw [integral_sub expOne_integrable_id (integrable_const 1), expOne_mean]
  simp

lemma expOne_integrable_centered_sq : Integrable (fun x : ℝ => (x - 1) ^ 2) expOne := by
  have h := (expOne_integrable_sq.sub (expOne_integrable_id.const_mul 2)).add
    (integrable_const (1 : ℝ))
  convert h using 1
  ext x
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma expOne_centered_second_moment : ∫ x, (x - 1) ^ 2 ∂expOne = 1 := by
  have h : (fun x : ℝ => (x - 1) ^ 2) = (fun x => x ^ 2 - 2 * x + 1) := by
    ext x
    ring
  have h2 : Integrable (fun x : ℝ => 2 * x) expOne := expOne_integrable_id.const_mul 2
  have h3 : Integrable (fun x : ℝ => x ^ 2 - 2 * x) expOne :=
    expOne_integrable_sq.sub h2
  have h4 : Integrable (fun _ : ℝ => (1 : ℝ)) expOne := integrable_const 1
  rw [h, integral_add h3 h4, integral_sub expOne_integrable_sq h2,
    integral_const_mul, expOne_second_moment, expOne_mean]
  norm_num

lemma expOne_integrable_laplace (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x => Real.exp (-s * x)) expOne := by
  rw [expOne_integrable_iff]
  have h : (fun x : ℝ => Real.exp (-x) • Real.exp (-s * x)) =
      (fun x => Real.exp (-(1+s) * x)) := by
    ext x
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

lemma expOne_laplace (s : ℝ) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-s * x) ∂expOne = 1 / (1 + s) := by
  rw [expOne_integral]
  simp_rw [smul_eq_mul, ← Real.exp_add]
  have h : ∀ x : ℝ, -x + -s * x = -(1+s) * x := by intro x; ring
  simp_rw [h]
  rw [integral_exp_mul_Ioi (by linarith : -(1+s) < 0)]
  simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg]

lemma expOne_integrable_centered_characteristic (u y : ℝ) :
    Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (u : ℂ) * (y : ℂ) * ((x : ℂ) - 1))) expOne := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun x => by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma expOne_centered_characteristic (u y : ℝ) :
    ∫ x, Complex.exp (Complex.I * (u : ℂ) * (y : ℂ) * ((x : ℂ) - 1)) ∂expOne =
      Complex.exp (-Complex.I * (u : ℂ) * (y : ℂ)) /
        (1 - Complex.I * (u : ℂ) * (y : ℂ)) := by
  rw [expOne_integral]
  simp_rw [Complex.real_smul, Complex.ofReal_exp]
  have h : ∀ x : ℝ,
      Complex.exp (- (x : ℂ)) *
        Complex.exp (Complex.I * (u : ℂ) * (y : ℂ) * ((x : ℂ) - 1)) =
      Complex.exp (-Complex.I * (u : ℂ) * (y : ℂ)) *
        Complex.exp ((Complex.I * (u : ℂ) * (y : ℂ) - 1) * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [Complex.ofReal_neg, h]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show Complex.I * (u : ℂ) * (y : ℂ) - 1 =
    -(1 - Complex.I * (u : ℂ) * (y : ℂ)) by ring, div_neg]
  ring

end LaguerrePolyaEvolutions
