module

public import InterlacingDiffusions.Analysis.KarlinMcGregor

/-! Gaussian scalar and ordered determinant convolution identities.
All measures and integrals are the actual real Lebesgue ones. These analytic
identities assert no killed-process construction or identification. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace InterlacingDiffusions

/-- Complete-square factorization of two Gaussian transition densities. -/
theorem gaussianPDFReal_mul_factorization (x y z : ℝ) {s t : ℝ≥0}
    (hs : s ≠ 0) (ht : t ≠ 0) :
    gaussianPDFReal x s y * gaussianPDFReal y t z =
      gaussianPDFReal x (s + t) z *
        gaussianPDFReal (((t : ℝ) * x + (s : ℝ) * z) / ((s : ℝ) + t))
          (s * t / (s + t)) y := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hsum : (s : ℝ) + t ≠ 0 := ne_of_gt (add_pos (by positivity) (by positivity))
  have hquad :
      -(y - x) ^ 2 / (2 * (s : ℝ)) + -(z - y) ^ 2 / (2 * (t : ℝ)) =
        -(z - x) ^ 2 / (2 * ((s : ℝ) + t)) +
          -(y - ((t : ℝ) * x + (s : ℝ) * z) / ((s : ℝ) + t)) ^ 2 /
            (2 * ((s : ℝ) * t / ((s : ℝ) + t))) := by
    field_simp
    ring
  have hroots :
      Real.sqrt (2 * Real.pi * (s : ℝ)) * Real.sqrt (2 * Real.pi * (t : ℝ)) =
        Real.sqrt (2 * Real.pi * ((s : ℝ) + t)) *
          Real.sqrt (2 * Real.pi * ((s : ℝ) * t / ((s : ℝ) + t))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  rw [← Real.exp_add, ← Real.exp_add, ← mul_inv, ← mul_inv, hroots, hquad]

/-- The product in scalar Gaussian Chapman--Kolmogorov is actually integrable. -/
theorem integrable_gaussianPDFReal_comp (x z : ℝ) {s t : ℝ≥0}
    (hs : s ≠ 0) (ht : t ≠ 0) :
    Integrable (fun y : ℝ => gaussianPDFReal x s y * gaussianPDFReal y t z) volume := by
  simp_rw [gaussianPDFReal_mul_factorization _ _ _ hs ht]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- Actual scalar Chapman--Kolmogorov for Gaussian densities with variance
parameters equal to standard Brownian time. -/
theorem integral_gaussianPDFReal_comp (x z : ℝ) {s t : ℝ≥0}
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ y : ℝ, gaussianPDFReal x s y * gaussianPDFReal y t z) =
      gaussianPDFReal x (s + t) z := by
  have hu : s * t / (s + t) ≠ 0 := by positivity
  simp_rw [gaussianPDFReal_mul_factorization _ _ _ hs ht]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hu, mul_one]

/-- Integrability of the Gaussian determinant convolution on the actual
ordered chamber. -/
theorem integrableOn_gaussian_determinant_comp {n : ℕ} (x z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    IntegrableOn (fun y : Fin n → ℝ =>
      determinantKernel (fun a b => gaussianPDFReal a s b) x y *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z)
      (strictChamber n) volume := by
  simpa only [volume_pi] using
    integrableOn_determinantKernel_comp volume
      (fun a b => gaussianPDFReal a s b) (fun a b => gaussianPDFReal a t b) x z
      (fun i j => integrable_gaussianPDFReal_comp (x i) (z j) hs ht)

/-- Actual ordered Gaussian determinant Chapman--Kolmogorov. This signed
analytic equality does not supply positivity or a killed-process law. -/
theorem integral_gaussian_determinant_comp {n : ℕ} (x z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      determinantKernel (fun a b => gaussianPDFReal a s b) x y *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z) =
      determinantKernel (fun a b => gaussianPDFReal a (s + t) b) x z := by
  simpa only [volume_pi] using
    integral_determinantKernel_comp volume
      (fun a b => gaussianPDFReal a s b) (fun a b => gaussianPDFReal a t b)
      (fun a b => gaussianPDFReal a (s + t) b) x z
      (fun i j => integrable_gaussianPDFReal_comp (x i) (z j) hs ht)
      (fun i j => integral_gaussianPDFReal_comp (x i) (z j) hs ht)

end InterlacingDiffusions
