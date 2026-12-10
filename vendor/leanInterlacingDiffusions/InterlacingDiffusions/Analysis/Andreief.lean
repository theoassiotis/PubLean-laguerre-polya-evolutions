module

public import InterlacingDiffusions.Analysis.IidVandermonde

/-! Andreief's identity on the actual finite product measure.
The only integrability assumptions are on pairwise products. No positivity,
ordered-chamber, transition-kernel, or stochastic identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false in
private theorem andreief_expansion {n : ℕ} (f g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) :
    (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det := by
  rw [Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [mul_assoc, ← Matrix.det_mul_row]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem andreief_term_integrable {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ)
    (σ : Equiv.Perm (Fin n)) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det)
      (Measure.pi (fun _ : Fin n => μ)) := by
  have ht (y : Fin n → ℝ) :
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det =
        (Matrix.of (fun i j => f (σ i) (y i) * g j (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [ht]
  exact integrable_det_rows_pi (fun _ : Fin n => μ)
    (fun i j t => f (σ i) t * g j t) (fun i j => hfg (σ i) j)

/-- Pairwise integrability suffices for integrability of the determinant product
on the actual product measure. -/
theorem integrable_andreief {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.of (fun i j => f i (y j))).det *
        (Matrix.of (fun i j => g i (y j))).det)
      (Measure.pi (fun _ : Fin n => μ)) := by
  simp_rw [andreief_expansion]
  apply integrable_finsetSum
  intro σ hσ
  exact (andreief_term_integrable μ f g hfg σ).const_mul _

set_option backward.isDefEq.respectTransparency false in
private theorem andreief_term_integral {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ)
    (σ : Equiv.Perm (Fin n)) :
    (∫ y : Fin n → ℝ, (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det
      ∂Measure.pi (fun _ : Fin n => μ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (Matrix.of (fun i j => ∫ t, f i t * g j t ∂μ)).det := by
  have ht (y : Fin n → ℝ) :
      (Matrix.of (fun i j => f (σ j) (y j) * g i (y j))).det =
        (Matrix.of (fun i j => f (σ i) (y i) * g j (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [ht]
  rw [integral_det_rows_pi (fun _ : Fin n => μ)
    (fun i j t => f (σ i) t * g j t) (fun i j => hfg (σ i) j)]
  exact Matrix.det_permute σ (Matrix.of (fun i j => ∫ t, f i t * g j t ∂μ))

/-- Andreief's identity for the full finite product measure, with the exact
factorial normalization and pairwise-product integrability hypotheses. -/
theorem integral_andreief {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) μ) :
    (∫ y : Fin n → ℝ,
      (Matrix.of (fun i j => f i (y j))).det *
        (Matrix.of (fun i j => g i (y j))).det
      ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.factorial : ℝ) * (Matrix.of (fun i j => ∫ t, f i t * g j t ∂μ)).det := by
  simp_rw [andreief_expansion]
  rw [integral_finsetSum _ (fun σ _ => (andreief_term_integrable μ f g hfg σ).const_mul _)]
  simp_rw [integral_const_mul, andreief_term_integral μ f g hfg]
  have hsign (σ : Equiv.Perm (Fin n)) :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    norm_cast
    simp
  simp_rw [← mul_assoc, hsign, one_mul]
  simp [Fintype.card_perm]

end InterlacingDiffusions
