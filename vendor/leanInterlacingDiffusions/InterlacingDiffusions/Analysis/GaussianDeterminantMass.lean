module

public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! Actual integrability and mass bounds for Gaussian determinant densities.
The absolute-value estimate uses the permanent and does not assume total
positivity or identify a killed stochastic transition law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace InterlacingDiffusions

/-- The permanent bounds the absolute determinant of an entrywise nonnegative
real matrix. -/
theorem abs_det_le_permanent_of_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : |M.det| ≤ M.permanent := by
  rw [Matrix.det_apply', Matrix.permanent]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [abs_mul, abs_unit_intCast, one_mul,
        abs_of_nonneg (Finset.prod_nonneg (fun i _ => hM (σ i) i))]

/-- The Gaussian permanent majorant. -/
def gaussianPermanent {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => gaussianPDFReal (x i) v (y j))).permanent

theorem gaussianPermanent_nonneg {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    0 ≤ gaussianPermanent x v y :=
  Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg
    (fun i _ => gaussianPDFReal_nonneg (x (σ i)) v (y i)))

theorem abs_gaussian_determinant_le_permanent {n : ℕ} (x y : Fin n → ℝ) (v : ℝ≥0) :
    |determinantKernel (fun a b => gaussianPDFReal a v b) x y| ≤ gaussianPermanent x v y :=
  abs_det_le_permanent_of_nonneg _ (fun i j => gaussianPDFReal_nonneg (x i) v (y j))

theorem gaussianPermanent_coordinatePerm {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    gaussianPermanent x v (y ∘ σ) = gaussianPermanent x v y :=
  Matrix.permanent_permute_rows σ (Matrix.of (fun i j => gaussianPDFReal (x i) v (y j)))

set_option backward.isDefEq.respectTransparency false in
theorem integrable_gaussianPermanent {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    Integrable (gaussianPermanent x v) volume := by
  rw [volume_pi]
  unfold gaussianPermanent Matrix.permanent
  apply integrable_finsetSum
  intro σ hσ
  exact Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (x (σ i)) v)

set_option backward.isDefEq.respectTransparency false in
/-- The determinant itself is integrable on full space, hence on the chamber. -/
theorem integrable_gaussian_determinant {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    Integrable (determinantKernel (fun a b => gaussianPDFReal a v b) x) volume := by
  have ht (y : Fin n → ℝ) : determinantKernel (fun a b => gaussianPDFReal a v b) x y =
      (Matrix.of (fun i j => gaussianPDFReal (x j) v (y i))).det := by
    unfold determinantKernel
    rw [← Matrix.det_transpose]
    rfl
  change Integrable (fun y : Fin n → ℝ =>
    determinantKernel (fun a b => gaussianPDFReal a v b) x y) volume
  simp_rw [ht]
  rw [volume_pi]
  exact integrable_det_rows_pi (fun _ : Fin n => volume)
    (fun i j t => gaussianPDFReal (x j) v t)
    (fun i j => integrable_gaussianPDFReal (x j) v)

theorem integrableOn_gaussian_determinant {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    IntegrableOn (determinantKernel (fun a b => gaussianPDFReal a v b) x)
      (strictChamber n) volume :=
  (integrable_gaussian_determinant x v).integrableOn

set_option backward.isDefEq.respectTransparency false in
theorem integral_gaussianPermanent {n : ℕ} (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ, gaussianPermanent x v y) = (n.factorial : ℝ) := by
  rw [volume_pi]
  unfold gaussianPermanent Matrix.permanent
  simp only [Matrix.of_apply]
  have hterm (σ : Equiv.Perm (Fin n)) :
      Integrable (fun y : Fin n → ℝ => ∏ i, gaussianPDFReal (x (σ i)) v (y i))
        (Measure.pi (fun _ : Fin n => volume)) :=
    Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (x (σ i)) v)
  rw [integral_finsetSum _ (fun σ _ => hterm σ)]
  simp_rw [integral_fintype_prod_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ hv, Fintype.card_perm]

theorem integral_gaussianPermanent_strictChamber {n : ℕ}
    (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n, gaussianPermanent x v y) = 1 := by
  have h := integral_eq_factorial_mul_integral_strictChamber_volume
    (gaussianPermanent x v) (integrable_gaussianPermanent x v)
    (gaussianPermanent_coordinatePerm x v)
  rw [integral_gaussianPermanent x hv] at h
  apply (mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero))
  simpa using h.symm

/-- The absolute Gaussian determinant has chamber integral at most one. -/
theorem integral_abs_gaussian_determinant_le_one {n : ℕ}
    (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      |determinantKernel (fun a b => gaussianPDFReal a v b) x y|) ≤ 1 := by
  rw [← integral_gaussianPermanent_strictChamber x hv]
  apply integral_mono (integrableOn_gaussian_determinant x v).abs
    (integrable_gaussianPermanent x v).integrableOn
  exact fun y => abs_gaussian_determinant_le_permanent x y v

/-- The signed Gaussian determinant chamber mass is at most one, without
requiring a total-positivity assumption. -/
theorem integral_gaussian_determinant_le_one {n : ℕ}
    (x : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      determinantKernel (fun a b => gaussianPDFReal a v b) x y) ≤ 1 := by
  rw [← integral_gaussianPermanent_strictChamber x hv]
  apply integral_mono (integrableOn_gaussian_determinant x v)
    (integrable_gaussianPermanent x v).integrableOn
  exact fun y => (le_abs_self _).trans (abs_gaussian_determinant_le_permanent x y v)

end InterlacingDiffusions
