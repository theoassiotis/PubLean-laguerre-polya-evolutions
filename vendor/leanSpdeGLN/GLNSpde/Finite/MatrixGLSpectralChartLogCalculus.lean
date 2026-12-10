module

public import GLNSpde.Finite.MatrixGLSpectralChartGramBound
public import GLNSpde.Finite.MatrixGLSpectralChartLogUniqueness
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Genuine local logarithmic derivative calculus for the actual spectral
comparison. The 2*x noise correction is retained exactly. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

/-- Actual second derivative of the logarithm of a smooth nonzero real
curve; used to transfer the proved spectral Hessian to log coordinates. -/
theorem spectralChart_second_deriv_log (f : ℝ → ℝ) (t : ℝ)
    (hf : ContDiffAt ℝ ∞ f t) (hzero : f t ≠ 0) :
    deriv (deriv (fun s => Real.log (f s))) t =
      (deriv (deriv f) t*f t-(deriv f t)^2)/(f t)^2 := by
  have hdf := ((hf.derivWithin (m:=1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hh := hdf.fun_div (hf.differentiableAt (by simp)).hasDerivAt hzero
  have he : deriv (fun s => Real.log (f s)) =ᶠ[𝓝 t] (fun s => deriv f s/f s) := by
    filter_upwards [(hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      hf.continuousAt.eventually_ne hzero] with s hs hn
    exact ((hs.differentiableAt (by simp)).hasDerivAt.log hn).deriv
  exact he.deriv_eq.trans (by simpa only [pow_two] using hh.deriv)

/-- Exact local gradient of log of a smooth real function. -/
theorem spectralChart_fderiv_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z v : E) (hf : ContDiffAt ℝ ∞ f z) (hzero : f z ≠ 0) :
    fderiv ℝ (fun w => Real.log (f w)) z v = fderiv ℝ f z v/f z := by
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.log hzero).fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Exact local Hessian contraction for log of a smooth real function. -/
theorem spectralChart_hessian_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z v : E) (hf : ContDiffAt ℝ ∞ f z) (hzero : f z ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun w => Real.log (f w))) z v v =
      (fderiv ℝ (fderiv ℝ f) z v v*f z-(fderiv ℝ f z v)^2)/(f z)^2 := by
  have hl : ContDiffAt ℝ ∞ (fun t:ℝ => f (z+t•v)) 0 := by
    have hb : ContDiffAt ℝ ∞ f (z+(0:ℝ)•v) := by simpa using hf
    exact hb.comp 0 (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hfirst : deriv (fun t:ℝ => f (z+t•v)) 0 = fderiv ℝ f z v := by
    have hb : DifferentiableAt ℝ f (z+(0:ℝ)•v) := by simpa using hf.differentiableAt (by simp)
    simpa using hb.deriv_comp_add_smul
  rw [← spectralChart_line_second_deriv _ z v (hf.log hzero)]
  rw [spectralChart_second_deriv_log _ 0 hl (by simpa using hzero),
    spectralChart_line_second_deriv _ z v hf,hfirst]
  simp only [zero_smul,add_zero]

/-- Exact unscaled source log drift. The quadratic-variation correction is
two because the actual unscaled coefficient is 2*x_i. -/
theorem spectralChart_unscaled_log_drift (θ : ℝ) {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    ((2*θ+2*(n:ℝ))*Real.exp (z i)+4*Draft.finiteInteraction 0 (fun j => Real.exp (z j)) i)/
        Real.exp (z i)-2 = 4*glLogParticleDrift θ z i+2*(n:ℝ) := by
  have hh := glFiniteDrift_exp_div θ z i
  unfold Draft.glFiniteDrift at hh
  have hn := Real.exp_ne_zero (z i)
  field_simp
  field_simp at hh
  nlinarith

end GLNSpde
