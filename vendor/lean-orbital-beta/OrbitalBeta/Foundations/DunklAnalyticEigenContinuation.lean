module

public import OrbitalBeta.Foundations.DunklTaylorGlobalEigenfunction
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Global continuation of actual integral Dunkl eigen-equations from a germ
at zero. Scalar-line analytic residuals remove the varying root denominators;
continuity then includes all collision points. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
@[simp] theorem swapComplexCoordinates_smul (i j : σ) (τ : ℂ) (z : σ → ℂ) :
    swapComplexCoordinates i j (τ • z) = τ • swapComplexCoordinates i j z := rfl

/-- Multiplying a line divided difference by its scalar parameter removes
the varying denominator, including at scalar zero. -/
theorem smul_analyticSwapDividedDifference_line_quotient (i j : σ)
    (f : (σ → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z))
    (z : σ → ℂ) (hij : z i ≠ z j) (τ : ℂ) :
    τ * analyticSwapDividedDifference i j f (τ • z) =
      (f (τ • z)-f (τ • swapComplexCoordinates i j z))/(z i-z j) := by
  apply (eq_div_iff (sub_ne_zero.mpr hij)).mpr
  have h := mul_analyticSwapDividedDifference i j f hf hdf (τ • z)
  rw [swapComplexCoordinates_smul] at h
  change ((τ*z i)-(τ*z j))*analyticSwapDividedDifference i j f (τ • z) = _ at h
  calc
    _ = ((τ*z i)-(τ*z j))*analyticSwapDividedDifference i j f (τ • z) := by ring
    _ = _ := h

/-- The residual along a complex scalar line has only constant denominators. -/
def dunklEigenLineResidual (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ)
    (a : ℂ) (z : σ → ℂ) (τ : ℂ) : ℂ :=
  τ*fderiv ℂ f (τ • z) (Pi.single i 1) + (κ : ℂ)*
    ∑ j ∈ Finset.univ.erase i,
      (f (τ • z)-f (τ • swapComplexCoordinates i j z))/(z i-z j) - τ*a*f (τ • z)

/-- Genuine global analyticity of the scalar residual, for arbitrary complex
spectral value and arbitrary real coupling. -/
theorem analyticOnNhd_dunklEigenLineResidual (κ : ℝ) (i : σ)
    (f : (σ → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f univ) (a : ℂ) (z : σ → ℂ) :
    AnalyticOnNhd ℂ (dunklEigenLineResidual κ i f a z) univ := by
  intro τ _
  have hline (w : σ → ℂ) : AnalyticAt ℂ (fun s : ℂ => s • w) τ :=
    analyticAt_id.smul analyticAt_const
  have hfline (w : σ → ℂ) : AnalyticAt ℂ (fun s : ℂ => f (s • w)) τ :=
    (hf (τ • w) (mem_univ _)).comp (f := fun s : ℂ => s • w) (hline w)
  have hdline : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (s • z)) τ :=
    (hf.fderiv (τ • z) (mem_univ _)).comp (f := fun s : ℂ => s • z) (hline z)
  have hdeval : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f (s • z) (Pi.single i 1)) τ :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : σ → ℂ)).analyticAt
      (fderiv ℂ f (τ • z))).comp (f := fun s : ℂ => fderiv ℂ f (s • z)) hdline
  have hsum : AnalyticAt ℂ (fun s : ℂ => ∑ j ∈ Finset.univ.erase i,
      (f (s • z)-f (s • swapComplexCoordinates i j z))/(z i-z j)) τ :=
    (Finset.univ.erase i).analyticAt_fun_sum (fun j _ =>
      ((hfline z).sub (hfline (swapComplexCoordinates i j z))).div_const (c := z i-z j))
  exact ((analyticAt_id.mul hdeval).add (analyticAt_const.mul hsum)).sub
    ((analyticAt_id.mul analyticAt_const).mul (hfline z))

/-- At a regular direction the residual is exactly the scalar times the
actual eigen-equation residual, even at scalar zero. -/
theorem dunklEigenLineResidual_eq (κ : ℝ) (i : σ)
    (f : (σ → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hdf : Continuous (fun z => fderiv ℂ f z)) (a : ℂ) (z : σ → ℂ)
    (hregular : ∀ j, j ≠ i → z i ≠ z j) (τ : ℂ) :
    dunklEigenLineResidual κ i f a z τ =
      τ*(dunklAnalytic κ i f (τ • z)-a*f (τ • z)) := by
  have hsum : (∑ j ∈ Finset.univ.erase i,
      (f (τ • z)-f (τ • swapComplexCoordinates i j z))/(z i-z j)) =
      τ*∑ j ∈ Finset.univ.erase i, analyticSwapDividedDifference i j f (τ • z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (smul_analyticSwapDividedDifference_line_quotient i j f hf hdf z
      (hregular j (Finset.mem_erase.mp hj).1) τ).symm
  unfold dunklEigenLineResidual dunklAnalytic
  rw [hsum]
  ring

/-- A germ eigen-equation for a globally analytic function holds at every
point regular for the chosen coordinate, by scalar analytic continuation. -/
theorem dunklAnalytic_eigenfunction_regular_of_germ (κ : ℝ) (i : σ)
    (f : (σ → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f univ) (a : ℂ)
    (hgerm : dunklAnalytic κ i f =ᶠ[𝓝 (0 : σ → ℂ)] (fun w => a*f w))
    (z : σ → ℂ) (hregular : ∀ j, j ≠ i → z i ≠ z j) :
    dunklAnalytic κ i f z = a*f z := by
  have hdiff : Differentiable ℂ f := fun w => (hf w (mem_univ _)).differentiableAt
  have hdf : Continuous (fun w => fderiv ℂ f w) :=
    continuous_iff_continuousAt.mpr (fun w => (hf.fderiv w (mem_univ _)).continuousAt)
  have hline₀ : Tendsto (fun τ : ℂ => τ • z) (𝓝 0) (𝓝 (0 : σ → ℂ)) := by
    have hc : Continuous (fun τ : ℂ => τ • z) := continuous_id.smul continuous_const
    convert! hc.tendsto (0 : ℂ) using 1; simp
  have hlocal : dunklEigenLineResidual κ i f a z =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hline₀.eventually hgerm] with τ hτ
    rw [dunklEigenLineResidual_eq κ i f hdiff hdf a z hregular, hτ, sub_self, mul_zero]
    rfl
  have hzero := (analyticOnNhd_dunklEigenLineResidual κ i f hf a z).eq_of_eventuallyEq
    (analyticOnNhd_const : AnalyticOnNhd ℂ (0 : ℂ → ℂ) univ) hlocal
  have h : dunklEigenLineResidual κ i f a z 1 = 0 := congrFun hzero (1 : ℂ)
  rw [dunklEigenLineResidual_eq κ i f hdiff hdf a z hregular, one_smul, one_mul] at h
  exact sub_eq_zero.mp h

/-- Every actual germ eigen-equation of a globally analytic function extends
to ALL complex points, including every collision. No parameter positivity,
real spectral value or finite kernel-span premise is required. -/
theorem dunklAnalytic_eigenfunction_of_germ (κ : ℝ) (i : σ)
    (f : (σ → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f univ) (a : ℂ)
    (hgerm : dunklAnalytic κ i f =ᶠ[𝓝 (0 : σ → ℂ)] (fun w => a*f w))
    (z : σ → ℂ) : dunklAnalytic κ i f z = a*f z := by
  have hdf : Continuous (fun w => fderiv ℂ f w) :=
    continuous_iff_continuousAt.mpr (fun w => (hf.fderiv w (mem_univ _)).continuousAt)
  have hfc : Continuous f :=
    continuous_iff_continuousAt.mpr (fun w => (hf w (mem_univ _)).continuousAt)
  have heq : dunklAnalytic κ i f = fun w => a*f w := by
    apply Continuous.ext_on (dense_dunklRegularFor i)
      (continuous_dunklAnalytic κ i f hdf) (continuous_const.mul hfc)
    intro w hw
    exact dunklAnalytic_eigenfunction_regular_of_germ κ i f hf a hgerm w hw
  exact congrFun heq z

/-- Simultaneous family version with arbitrary complex spectral vector. -/
theorem dunklAnalytic_jointEigenfunction_of_germ (κ : ℝ)
    (f : (σ → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f univ) (a : σ → ℂ)
    (hgerm : ∀ i : σ, dunklAnalytic κ i f =ᶠ[𝓝 (0 : σ → ℂ)] (fun w => a i*f w)) :
    ∀ (i : σ) (z : σ → ℂ), dunklAnalytic κ i f z = a i*f z :=
  fun i z => dunklAnalytic_eigenfunction_of_germ κ i f hf (a i) (hgerm i) z

end OrbitalBeta.Foundations
