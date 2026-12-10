module

public import GLNSpde.Finite.LogIntertwining
public import InterlacingDiffusions.Analysis.GaussianConvolution

/-! The finite transition density from Proposition 2.1 satisfies the
Chapman–Kolmogorov equation on strictly increasing log rows. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal

namespace GLNSpde

private theorem glLogGaussian_det_shift_final (θ : ℝ) {n : ℕ} (t : ℝ≥0)
    (x y : Fin n → ℝ) :
    determinantKernel (glLogGaussian θ n t) x y =
      determinantKernel (fun a b => gaussianPDFReal a t b) x
        (fun i => y i - glLogDrift θ n * t) := by
  unfold determinantKernel glLogGaussian
  congr 1
  ext i j
  exact (gaussianPDFReal_sub (y j) (glLogDrift θ n * t)).symm

theorem integrableOn_glLogGaussian_det_comp (θ : ℝ) {n : ℕ} (x z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    IntegrableOn (fun y => determinantKernel (glLogGaussian θ n s) x y *
        determinantKernel (glLogGaussian θ n t) y z) (strictChamber n) := by
  simp_rw [glLogGaussian_det_shift_final θ t]
  exact integrableOn_gaussian_determinant_comp (fun i => x i + glLogDrift θ n * s)
    (fun i => z i - glLogDrift θ n * t) hs ht

theorem integral_glLogGaussian_det_comp (θ : ℝ) {n : ℕ} (x z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      determinantKernel (glLogGaussian θ n s) x y *
        determinantKernel (glLogGaussian θ n t) y z) =
      determinantKernel (glLogGaussian θ n (s + t)) x z := by
  simp_rw [glLogGaussian_det_shift_final θ t]
  calc
    _ = determinantKernel (fun a b => gaussianPDFReal a (s + t) b)
          (fun i => x i + glLogDrift θ n * s) (fun i => z i - glLogDrift θ n * t) :=
      integral_gaussian_determinant_comp _ _ hs ht
    _ = _ := by
      unfold determinantKernel glLogGaussian
      congr 1
      ext i j
      simp only [Matrix.of_apply, gaussianPDFReal_sub, NNReal.coe_add, mul_add, add_assoc]

end GLNSpde
