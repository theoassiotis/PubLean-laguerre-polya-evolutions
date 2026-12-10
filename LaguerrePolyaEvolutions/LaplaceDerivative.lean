module

public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace LaguerrePolyaEvolutions

/-- The real Laplace transform of a law on the real line. -/
noncomputable def nonnegLaplace (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (-s * x) ∂ν

section

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x)

include hν

lemma nonnegLaplace_integrableExpSet :
    Ioi (0 : ℝ) ⊆ integrableExpSet (fun x : ℝ => -x) ν := by
  intro s hs
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [hν] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr hx))

lemma nonnegLaplace_mem_interior {s : ℝ} (hs : 0 < s) :
    s ∈ interior (integrableExpSet (fun x : ℝ => -x) ν) :=
  interior_maximal (nonnegLaplace_integrableExpSet ν hν) isOpen_Ioi hs

omit hν [IsProbabilityMeasure ν] in
lemma nonnegLaplace_eq_mgf : nonnegLaplace ν = mgf (fun x : ℝ => -x) ν := by
  ext s
  simp only [nonnegLaplace, mgf, mul_neg, neg_mul]

lemma nonnegLaplace_integrable_pow (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => (-x) ^ n * Real.exp (-s * x)) ν := by
  simpa only [mul_neg, neg_mul] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (nonnegLaplace_mem_interior ν hν hs) n

/-- Every derivative of a nonnegative law's Laplace transform on the positive half-line. -/
lemma iteratedDeriv_nonnegLaplace (n : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv n (nonnegLaplace ν) s =
      ∫ x, (-x) ^ n * Real.exp (-s * x) ∂ν := by
  rw [nonnegLaplace_eq_mgf]
  simpa only [mul_neg, neg_mul] using
    iteratedDeriv_mgf (nonnegLaplace_mem_interior ν hν hs) n

end

/-- The sharp pointwise bound underlying the uniform derivative estimate. -/
lemma pow_mul_exp_neg_le (n : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ n * Real.exp (-s * x) ≤ ((n : ℝ) / (Real.exp 1 * s)) ^ n := by
  rcases n.eq_zero_or_pos with hn | hn
  · subst n
    simpa using Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hx)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb : x * Real.exp (-(s * x / (n : ℝ))) ≤ (n : ℝ) / (Real.exp 1 * s) := by
    calc
      _ = ((n : ℝ) / s) *
          ((s * x / (n : ℝ)) * Real.exp (-(s * x / (n : ℝ)))) := by
        field_simp
      _ ≤ ((n : ℝ) / s) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one _)
          (div_nonneg hn'.le hs.le)
      _ = (n : ℝ) / (Real.exp 1 * s) := by
        rw [Real.exp_neg]
        ring
  have hp := pow_le_pow_left₀ (mul_nonneg hx (Real.exp_nonneg _)) hb n
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  have he : (n : ℝ) * -(s * x / (n : ℝ)) = -s * x := by
    field_simp
  rwa [he] at hp

/-- Equality in the sharp pointwise estimate occurs at `x = n/s`. -/
lemma pow_mul_exp_neg_max (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ((n : ℝ) / s) ^ n * Real.exp (-s * ((n : ℝ) / s)) =
      ((n : ℝ) / (Real.exp 1 * s)) ^ n := by
  have he : -s * ((n : ℝ) / s) = -(n : ℝ) := by field_simp
  rw [he, Real.exp_neg, show (n : ℝ) = (n : ℝ) * 1 by ring,
    Real.exp_nat_mul, div_pow, mul_pow]
  ring

/-- Equation (30): the sharp uniform derivative bound, including order zero. -/
lemma norm_iteratedDeriv_nonnegLaplace_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    |iteratedDeriv n (nonnegLaplace ν) s| ≤
      ((n : ℝ) / (Real.exp 1 * s)) ^ n := by
  rw [iteratedDeriv_nonnegLaplace ν hν n hs]
  apply abs_integral_le_integral_abs.trans
  have hb : ∀ᵐ x ∂ν, |(-x) ^ n * Real.exp (-s * x)| ≤
      ((n : ℝ) / (Real.exp 1 * s)) ^ n := by
    filter_upwards [hν] with x hx
    simpa [abs_mul, abs_pow, abs_of_nonneg hx, Real.exp_nonneg] using
      pow_mul_exp_neg_le n hs hx
  have hi := integral_mono_ae (nonnegLaplace_integrable_pow ν hν n hs).abs
    (integrable_const (((n : ℝ) / (Real.exp 1 * s)) ^ n)) hb
  simpa using hi

end LaguerrePolyaEvolutions
