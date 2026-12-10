import GLNSpde.Entire.GLLogarithmicPathResidual
import GLNSpde.Entire.EntireSpectralTimeIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The time-integrated Burgers drift and its residual are holomorphic
away from the real particle axis. The spectral derivative commutes with
the time integral on each compact interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace GLNSpde

open Draft

theorem continuousOn_glLogarithmicDrift_and_deriv (θ : ℝ) :
    let S : Set (Entire × ℂ) := {q | q.1.val q.2 ≠ 0}
    ContinuousOn (fun q : Entire × ℂ => glLogarithmicDrift θ q.1 q.2) S ∧
      ContinuousOn (fun q : Entire × ℂ => deriv (glLogarithmicDrift θ q.1) q.2) S := by
  let S : Set (Entire × ℂ) := {q | q.1.val q.2 ≠ 0}
  have h₀ := continuous_entire_eval
  have h₁ : Continuous (fun q : Entire × ℂ => deriv q.1.val q.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun q : Entire × ℂ => deriv₂ q.1.val q.2) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp continuous_fst).prodMk continuous_snd)
  have hz : ContinuousOn (fun q : Entire × ℂ => q.2) S := continuous_snd.continuousOn
  have hψ : ContinuousOn (fun q : Entire × ℂ => entireLogDerivative q.1 q.2) S :=
    h₁.continuousOn.div h₀.continuousOn fun _ hq => hq
  have hdψ : ContinuousOn (fun q : Entire × ℂ => deriv (entireLogDerivative q.1) q.2) S := by
    apply ((h₂.continuousOn.div h₀.continuousOn (fun q (hq : q ∈ S) => hq)).sub (hψ.pow 2)).congr
    intro q hq
    exact (hasDerivAt_entireLogDerivative q.1 q.2 hq).deriv
  refine ⟨((hz.const_mul ((θ : ℂ) / 2)).mul hψ).sub (((hz.pow 2).div_const 2).mul (hψ.pow 2)), ?_⟩
  apply ((((hψ.add (hz.mul hdψ)).const_mul ((θ : ℂ) / 2)).sub (hz.mul (hψ.pow 2))).sub
    (((hz.pow 2).mul hψ).mul hdψ)).congr
  intro q hq
  exact deriv_glLogarithmicDrift θ q.1 hq

theorem differentiableAt_glLogarithmicDrift (θ : ℝ) (f : Entire) (z : ℂ)
    (hz : f.val z ≠ 0) : DifferentiableAt ℂ (glLogarithmicDrift θ f) z := by
  have hψ := (hasDerivAt_entireLogDerivative f z hz).differentiableAt
  unfold glLogarithmicDrift
  exact (((differentiableAt_id (x := z)).const_mul ((θ : ℂ) / 2)).mul hψ).sub
    ((((differentiableAt_id (x := z)).pow 2).div_const 2).mul (hψ.pow 2))

/-- Differentiate the time primitive of the logarithmic drift in a
nonreal spectral neighborhood. Compactness yields an integrable bound
for the derivative throughout a common spectral disk. -/
theorem hasDerivAt_glLogarithmicDrift_timeIntegral (θ : ℝ) (p : Path LPPlus) (t : Time)
    (z : ℂ) (hz : z.im ≠ 0) :
    HasDerivAt (fun w => timeIntegral (fun r => glLogarithmicDrift θ (p r).val w) t)
      (timeIntegral (fun r => deriv (glLogarithmicDrift θ (p r).val) z) t) z := by
  let q : Path Entire := (⟨Subtype.val, continuous_subtype_val⟩ : C(LPPlus, Entire)).comp p
  exact hasDerivAt_entireTimeIntegral_of_zeroFree (U := {w : ℂ | w.im ≠ 0})
    (isOpen_ne_fun Complex.continuous_im continuous_const) q t (glLogarithmicDrift θ)
    (continuousOn_glLogarithmicDrift_and_deriv θ).1 (continuousOn_glLogarithmicDrift_and_deriv θ).2
    (differentiableAt_glLogarithmicDrift θ) (fun r _ w hw => positiveLogDerivative_ne_pole (p r) w hw) z hz

theorem differentiableOn_glLogResidual (θ : ℝ) (p : Path LPPlus) (t : Time) :
    DifferentiableOn ℂ (fun z => glLogResidual θ z t p) {z | z.im ≠ 0} := by
  let U : Set ℂ := {z | z.im ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun Complex.continuous_im continuous_const
  have hψ (s : Time) : DifferentiableOn ℂ (entireLogDerivative (p s).val) U := by
    intro z hz
    exact (hasDerivAt_entireLogDerivative (p s).val z
      (positiveLogDerivative_ne_pole (p s) z hz)).differentiableAt.differentiableWithinAt
  have hI : DifferentiableOn ℂ (fun z => timeIntegral (fun r => glLogarithmicDrift θ (p r).val z) t) U :=
    fun z hz => (hasDerivAt_glLogarithmicDrift_timeIntegral θ p t z hz).differentiableAt.differentiableWithinAt
  have hD : DifferentiableOn ℂ (fun z => timeIntegral (fun r => deriv (glLogarithmicDrift θ (p r).val) z) t) U :=
    (hI.deriv hU).congr fun z hz => (hasDerivAt_glLogarithmicDrift_timeIntegral θ p t z hz).deriv.symm
  exact ((hψ t).sub (hψ 0)).sub hD

/-- A single pathwise version of the logarithmic residual is holomorphic
at every nonreal spectral point, for every time and every positive path. -/
theorem analyticOnNhd_glLogResidual (θ : ℝ) (p : Path LPPlus) (t : Time) :
    AnalyticOnNhd ℂ (fun z => glLogResidual θ z t p) {z | z.im ≠ 0} :=
  (differentiableOn_glLogResidual θ p t).analyticOnNhd (isOpen_ne_fun Complex.continuous_im continuous_const)

end GLNSpde
