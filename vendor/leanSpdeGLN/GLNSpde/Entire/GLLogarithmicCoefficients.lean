module

public import GLNSpde.Entire.Covariation

/-! Algebra of the logarithmic transform in Proposition 2.19.
All the identities are exact at a nonzero value of the entire function. -/

@[expose] public section

namespace GLNSpde
open Draft

/-- The logarithmic derivative, defined on the complement of the zeros
when used in the equation. -/
noncomputable def entireLogDerivative (f : Entire) (z : ℂ) : ℂ :=
  deriv f.val z / f.val z

theorem hasDerivAt_entireLogDerivative (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    HasDerivAt (entireLogDerivative f)
      (deriv₂ f.val z / f.val z - (entireLogDerivative f z) ^ 2) z := by
  have h₁ := ((differentiable_deriv_entire f) z).hasDerivAt
  have h₀ := (f.property z).hasDerivAt
  change HasDerivAt (deriv f.val / (f.val : ℂ → ℂ))
    (deriv₂ f.val z / f.val z - (deriv f.val z / f.val z) ^ 2) z
  convert h₁.div h₀ hz using 1
  unfold deriv₂
  field_simp [hz]

/-- The drift after the scalar logarithmic Itô correction, before taking
the spectral derivative. This is the primitive of the drift in (53). -/
noncomputable def glLogarithmicDrift (θ : ℝ) (f : Entire) (z : ℂ) : ℂ :=
  (θ : ℂ) / 2 * z * entireLogDerivative f z - z ^ 2 / 2 * (entireLogDerivative f z) ^ 2

theorem glLogarithmicDrift_eq_normalized (θ : ℝ) (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    glLogarithmicDrift θ f z = glDrift θ f.val z / f.val z -
      covariationDensity f.val z z / (2 * (f.val z)^2) := by
  simp only [glLogarithmicDrift, glDrift, entireLogDerivative, covariationDensity, ite_true]
  field_simp [hz]
  ring

/-- The bilinear kernel after the scalar logarithmic transform. Its mixed
spectral derivative is the bracket density in (54). -/
noncomputable def logarithmicCovariationKernel (f : Entire) (z w : ℂ) : ℂ :=
  covariationDensity f.val z w / (f.val z * f.val w)

theorem logarithmicCovariationKernel_offDiagonal (f : Entire) {z w : ℂ}
    (hz : f.val z ≠ 0) (hw : f.val w ≠ 0) (hzw : z ≠ w) :
    logarithmicCovariationKernel f z w =
      -z * w * (entireLogDerivative f z - entireLogDerivative f w) / (z - w) := by
  simp only [logarithmicCovariationKernel, covariationDensity, ite_eq_right hzw, entireLogDerivative]
  field_simp [hz, hw, sub_ne_zero.mpr hzw]
  ring

theorem logarithmicCovariationKernel_diagonal (f : Entire) {z : ℂ} (hz : f.val z ≠ 0) :
    logarithmicCovariationKernel f z z = -z ^ 2 * deriv (entireLogDerivative f) z := by
  rw [(hasDerivAt_entireLogDerivative f z hz).deriv]
  simp only [logarithmicCovariationKernel, covariationDensity, ite_true, entireLogDerivative]
  field_simp [hz]
  ring

theorem continuousOn_logarithmicCovariationKernel (f : Entire) :
    ContinuousOn (fun q : ℂ × ℂ => logarithmicCovariationKernel f q.1 q.2)
      {q | f.val q.1 ≠ 0 ∧ f.val q.2 ≠ 0} := by
  have h := continuous_covariationDensity_entire.comp ((show Continuous (fun _ : ℂ × ℂ => f) from
    continuous_const).prodMk
    (continuous_id : Continuous (id : ℂ × ℂ → ℂ × ℂ)))
  exact h.continuousOn.div ((f.val.continuous.comp continuous_fst).mul
    (f.val.continuous.comp continuous_snd)).continuousOn (fun _ hq => mul_ne_zero hq.1 hq.2)

end GLNSpde
