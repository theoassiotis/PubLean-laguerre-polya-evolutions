import GLNSpde.Entire.LogDerivativeItoCoefficients

/-! The mixed derivative of the logarithmic covariance is jointly
continuous in the entire function and both zero-free spectral points. -/

noncomputable section

open Set

namespace GLNSpde
open Draft

/-- Exact jet formula for the mixed logarithmic covariation derivative.
The optional scalar gives simultaneously the GL and Cauchy normalizations. -/
theorem logarithmicCovariationMixedDeriv_eq_jets (β : ℂ) (f : Entire) (z w : ℂ)
    (hz : f.val z ≠ 0) (hw : f.val w ≠ 0) :
    deriv (fun a => deriv (fun b => β * logarithmicCovariationKernel f a b) w) z =
      β * ((deriv (fun a => deriv (covariationDensity f.val a) w) z * f.val w -
        deriv (fun a => covariationDensity f.val a w) z * deriv f.val w) * f.val z -
        (deriv (covariationDensity f.val z) w * f.val w -
          covariationDensity f.val z w * deriv f.val w) * deriv f.val z) /
        (f.val z ^ 2 * f.val w ^ 2) := by
  have hK (a : ℂ) : (fun b => β * logarithmicCovariationKernel f a b) =
      fun b => β * covariationDensity f.val a b / (f.val a * f.val b) := by
    funext b
    unfold logarithmicCovariationKernel
    rw [mul_div_assoc]
  have hD : (fun a => deriv (fun b => β * logarithmicCovariationKernel f a b) w) =
      fun a => deriv (fun b => β * covariationDensity f.val a b / (f.val a * f.val b)) w :=
    funext fun a => congrArg (fun g : ℂ → ℂ => deriv g w) (hK a)
  rw [hD, mixed_deriv_normalizedSPDEBracket f β z w hz hw]
  field_simp [hz, hw]
  ring

/-- All variables of the strict zero-free spectral-pair chart may vary.
This includes the diagonal and real arguments. -/
theorem continuousOn_logarithmicCovariationMixedDeriv_offZero (β : ℂ) :
    ContinuousOn (fun q : Entire × (ℂ × ℂ) =>
      deriv (fun a => deriv (fun b => β * logarithmicCovariationKernel q.1 a b) q.2.2) q.2.1)
      {q | q.1.val q.2.1 ≠ 0 ∧ q.1.val q.2.2 ≠ 0} := by
  let V : Set (Entire × (ℂ × ℂ)) := {q | q.1.val q.2.1 ≠ 0 ∧ q.1.val q.2.2 ≠ 0}
  let J₁ (q : Entire × (ℂ × ℂ)) : Entire × ℂ := (q.1, q.2.1)
  let J₂ (q : Entire × (ℂ × ℂ)) : Entire × ℂ := (q.1, q.2.2)
  have hJ₁ : Continuous J₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hJ₂ : Continuous J₂ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hF₁ := continuous_entire_eval.comp hJ₁
  have hF₂ := continuous_entire_eval.comp hJ₂
  have hd₁ : Continuous (fun q : Entire × (ℂ × ℂ) => deriv q.1.val q.2.1) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp hJ₁.fst).prodMk hJ₁.snd)
  have hd₂ : Continuous (fun q : Entire × (ℂ × ℂ) => deriv q.1.val q.2.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp hJ₂.fst).prodMk hJ₂.snd)
  have hC := continuous_covariationDensity_entire
  have hC₁ := continuous_covariationDensity_deriv_left
  have hC₂ := continuous_covariationDensity_deriv_right
  have hC₁₂ := continuous_covariationDensity_deriv_mixed
  have hNum := ((((hC₁₂.mul hF₂).sub (hC₁.mul hd₂)).mul hF₁).sub
    (((hC₂.mul hF₂).sub (hC.mul hd₂)).mul hd₁)).const_mul β
  have hDen := (hF₁.pow 2).mul (hF₂.pow 2)
  have hForm := hNum.continuousOn.div (s := V) hDen.continuousOn
    (fun q hq => mul_ne_zero (pow_ne_zero 2 hq.1) (pow_ne_zero 2 hq.2))
  exact hForm.congr (fun q hq => logarithmicCovariationMixedDeriv_eq_jets β q.1 q.2.1 q.2.2 hq.1 hq.2)

end GLNSpde
