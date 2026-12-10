module

public import InterlacingDiffusions.Analysis.Andreief
public import InterlacingDiffusions.Analysis.GaussianVandermonde
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral

/-! Ordered determinant integrals and the Gaussian Vandermonde identity.
These are actual analytic identities. They do not establish positivity,
sub-Markov mass bounds, or identification with a killed stochastic process. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false in
/-- A product of two determinants is symmetric under coordinate permutations. -/
theorem det_product_coordinatePerm {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    (Matrix.of (fun i j => f i ((y ∘ σ) j))).det *
        (Matrix.of (fun i j => g i ((y ∘ σ) j))).det =
      (Matrix.of (fun i j => f i (y j))).det *
        (Matrix.of (fun i j => g i (y j))).det := by
  have hf : (Matrix.of (fun i j => f i ((y ∘ σ) j))) =
      (Matrix.of (fun i j => f i (y j))).submatrix id σ := rfl
  have hg : (Matrix.of (fun i j => g i ((y ∘ σ) j))) =
      (Matrix.of (fun i j => g i (y j))).submatrix id σ := rfl
  rw [hf, hg, Matrix.det_permute', Matrix.det_permute']
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    norm_cast
    simp
  rw [mul_mul_mul_comm, hsign, one_mul]

/-- Pairwise-product integrability gives actual integrability on the ordered
chamber; no chamber identity is included as an assumption. -/
theorem integrableOn_ordered_andreief {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ) :
    IntegrableOn (fun y : Fin n → ℝ =>
      (Matrix.of (fun i j => f i (y j))).det *
        (Matrix.of (fun i j => g i (y j))).det)
      (strictChamber n) (Measure.pi (fun _ : Fin n => μ)) :=
  (integrable_andreief μ f g hfg).integrableOn

/-- Ordered Andreief identity for a common diffuse sigma-finite measure.
The factorial from full-space Andreief cancels the number of chambers. -/
theorem integral_ordered_andreief {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ) :
    (∫ y : Fin n → ℝ in strictChamber n,
      (Matrix.of (fun i j => f i (y j))).det *
        (Matrix.of (fun i j => g i (y j))).det
      ∂Measure.pi (fun _ : Fin n => μ)) =
      (Matrix.of (fun i j => ∫ t, f i t * g j t ∂μ)).det := by
  have hchamber := integral_eq_factorial_mul_integral_strictChamber μ
    (fun y : Fin n → ℝ =>
      (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det)
    (integrable_andreief μ f g hfg) (det_product_coordinatePerm f g)
  rw [integral_andreief μ f g hfg] at hchamber
  exact (mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
    hchamber).symm

/-- The real determinant associated with a scalar kernel. No positivity is
part of this definition. -/
def determinantKernel {n : ℕ} (p : ℝ → ℝ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => p (x i) (y j))).det

private theorem det_monomial_columns {n : ℕ} (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
  rw [← Matrix.det_transpose]
  rfl

/-- Pairwise scalar integrability implies integrability of the signed
determinant convolution on the actual ordered chamber. -/
theorem integrableOn_determinantKernel_comp {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (p q : ℝ → ℝ → ℝ) (x z : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun t => p (x i) t * q t (z j)) μ) :
    IntegrableOn (fun y : Fin n → ℝ => determinantKernel p x y * determinantKernel q y z)
      (strictChamber n) (Measure.pi (fun _ : Fin n => μ)) := by
  have hg (y : Fin n → ℝ) : determinantKernel q y z =
      (Matrix.of (fun i j => q (y j) (z i))).det := by
    unfold determinantKernel
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [hg]
  exact integrableOn_ordered_andreief μ (fun i t => p (x i) t) (fun j t => q t (z j)) hint

/-- A signed determinant convolution follows from the actual scalar integral
identity, with pairwise integrability kept explicit. -/
theorem integral_determinantKernel_comp {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] (p q r : ℝ → ℝ → ℝ)
    (x z : Fin n → ℝ)
    (hint : ∀ i j, Integrable (fun t => p (x i) t * q t (z j)) μ)
    (hscalar : ∀ i j, ∫ t, p (x i) t * q t (z j) ∂μ = r (x i) (z j)) :
    (∫ y : Fin n → ℝ in strictChamber n,
      determinantKernel p x y * determinantKernel q y z
      ∂Measure.pi (fun _ : Fin n => μ)) = determinantKernel r x z := by
  have hg (y : Fin n → ℝ) : determinantKernel q y z =
      (Matrix.of (fun i j => q (y j) (z i))).det := by
    unfold determinantKernel
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [hg]
  rw [show determinantKernel p x =
    (fun y => (Matrix.of (fun i j => p (x i) (y j))).det) from rfl]
  rw [integral_ordered_andreief μ (fun i t => p (x i) t) (fun j t => q t (z j)) hint]
  unfold determinantKernel
  congr 1
  ext i j
  exact hscalar i j

/-- The ordered Gaussian determinant times the Vandermonde is integrable. -/
theorem integrableOn_gaussian_determinant_vandermonde {n : ℕ} (x : Fin n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    IntegrableOn (fun y : Fin n → ℝ =>
      determinantKernel (fun a b => gaussianPDFReal a v b) x y * vandermonde y)
      (strictChamber n) volume := by
  have h := integrableOn_ordered_andreief volume
    (fun i t => gaussianPDFReal (x i) v t) (fun j t => t ^ j.val)
    (fun i j => integrable_gaussianPDFReal_mul_pow (x i) hv j.val)
  simpa only [det_monomial_columns, determinantKernel, volume_pi] using h

/-- The actual ordered Gaussian determinant integral has the Vandermonde
eigenfunction. This analytic equality alone asserts no killed-process law. -/
theorem integral_gaussian_determinant_vandermonde {n : ℕ} (x : Fin n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      determinantKernel (fun a b => gaussianPDFReal a v b) x y * vandermonde y) =
      vandermonde x := by
  have h := integral_ordered_andreief volume
    (fun i t => gaussianPDFReal (x i) v t) (fun j t => t ^ j.val)
    (fun i j => integrable_gaussianPDFReal_mul_pow (x i) hv j.val)
  rw [det_gaussianPDFReal_moments x hv] at h
  simpa only [det_monomial_columns, determinantKernel, volume_pi] using h

end InterlacingDiffusions
