import GLNSpde.Entire.GLLogarithmicCoefficients
import GLNSpde.Entire.PositiveGLLogDerivative

/-! The drift in (53) varies continuously with the entire function
at every nonzero spectral value. -/

noncomputable section
open Set

namespace GLNSpde
open Draft

/-- Exact spectral derivative of the normalized logarithmic drift. -/
theorem deriv_glLogarithmicDrift (θ : ℝ) (f : Entire) {z : ℂ} (hz : f.val z ≠ 0) :
    deriv (glLogarithmicDrift θ f) z =
      (θ : ℂ) / 2 * (entireLogDerivative f z + z * deriv (entireLogDerivative f) z) -
        z * (entireLogDerivative f z)^2 -
        z^2 * entireLogDerivative f z * deriv (entireLogDerivative f) z := by
  let ψ := entireLogDerivative f
  have hψ : HasDerivAt ψ (deriv ψ z) z :=
    (hasDerivAt_entireLogDerivative f z hz).differentiableAt.hasDerivAt
  have h₀ : HasDerivAt (fun u : ℂ => u) 1 z := hasDerivAt_id z
  have h₁ := (h₀.fun_mul hψ).const_mul ((θ : ℂ) / 2)
  have h₂ := ((h₀.pow 2).div_const (2 : ℂ)).fun_mul (hψ.pow 2)
  have h : HasDerivAt (glLogarithmicDrift θ f)
      ((θ : ℂ) / 2 * (ψ z + z * deriv ψ z) - z * (ψ z)^2 -
        z^2 * ψ z * deriv ψ z) z := by
    convert h₁.fun_sub h₂ using 1
    · funext u
      unfold glLogarithmicDrift
      change (θ : ℂ) / 2 * u * ψ u - u ^ 2 / 2 * ψ u ^ 2 =
        (θ : ℂ) / 2 * (u * ψ u) - u ^ 2 / 2 * ψ u ^ 2
      ring
    · simp only [Pi.pow_apply, Nat.cast_ofNat, mul_one, one_mul]
      ring
  exact h.deriv

/-- The derivative of the logarithmic drift is continuous on the exact
nonvanishing domain, including for finite entire polynomial paths. -/
theorem continuousOn_deriv_glLogarithmicDrift (θ : ℝ) (z : ℂ) :
    ContinuousOn (fun f : Entire => deriv (glLogarithmicDrift θ f) z)
      {f | f.val z ≠ 0} := by
  let S : Set Entire := {f | f.val z ≠ 0}
  have he : Continuous (fun f : Entire => f.val z) :=
    (continuous_eval_const z).comp continuous_subtype_val
  have hψ : ContinuousOn (fun f : Entire => entireLogDerivative f z) S :=
    (he.comp continuous_entireDeriv).continuousOn.div he.continuousOn (fun _ hf => hf)
  have hd : ContinuousOn (fun f : Entire => deriv (entireLogDerivative f) z) S := by
    have h := ((he.comp (continuous_entireDeriv.comp continuous_entireDeriv)).continuousOn.div
      he.continuousOn (fun f (hf : f ∈ S) => hf)).sub (hψ.pow 2)
    apply h.congr
    intro f hf
    exact (hasDerivAt_entireLogDerivative f z hf).deriv
  have h₁ := (hψ.add (hd.const_mul z)).const_mul ((θ : ℂ) / 2)
  have h₂ := (hψ.pow 2).const_mul z
  have h₃ := ((hψ.const_mul (z^2)).mul hd)
  apply ((h₁.sub h₂).sub h₃).congr
  intro f hf
  exact deriv_glLogarithmicDrift θ f hf

/-- In the GL path space all nonreal evaluations lie in the
nonvanishing domain. -/
theorem continuous_glLogarithmicDriftDerivative (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun f : LPPlus => deriv (glLogarithmicDrift θ f.val) z) := by
  apply continuousOn_univ.mp
  exact (continuousOn_deriv_glLogarithmicDrift θ z).comp continuous_subtype_val.continuousOn
    (fun f _ => positiveLogDerivative_ne_pole f z hz)

end GLNSpde
