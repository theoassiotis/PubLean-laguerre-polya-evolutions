module

public import GLNSpde.Finite.MatrixGLSpectralChartGradient
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.RealDeriv

/-! Elementary checked second-order real-parameter calculus used by the
spectral chart. All derivatives below are genuine derivatives. -/

@[expose] public section

open Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000

namespace GLNSpde

/-- Second derivative of the product of two smooth complex curves. -/
theorem spectralChart_hasDerivAt_deriv_mul (f g : ℝ → ℂ) (t : ℝ)
    (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t) :
    HasDerivAt (deriv (fun s => f s * g s))
      (deriv (deriv f) t * g t + 2 * deriv f t * deriv g t +
        f t * deriv (deriv g) t) t := by
  have hf' := (hf.differentiableAt (by simp)).hasDerivAt
  have hg' := (hg.differentiableAt (by simp)).hasDerivAt
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((hf.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    ((hg.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hh := (hdf.mul hg').add (hf'.mul hdg)
  have he : deriv (fun s => f s * g s) =ᶠ[𝓝 t]
      (fun s => deriv f s * g s + f s * deriv g s) := by
    filter_upwards [(hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with s hfs hgs
    exact deriv_mul (hfs.differentiableAt (by simp)) (hgs.differentiableAt (by simp))
  convert hh.congr_of_eventuallyEq he using 1 <;> ring

/-- Differentiate the first derivative of a finite sum of smooth curves. -/
theorem spectralChart_hasDerivAt_deriv_sum {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℂ) (t : ℝ) (hf : ∀ i, ContDiffAt ℝ ∞ (f i) t) :
    HasDerivAt (deriv (fun s => ∑ i, f i s)) (∑ i, deriv (deriv (f i)) t) t := by
  have hd (i : ι) : HasDerivAt (deriv (f i)) (deriv (deriv (f i)) t) t :=
    (((hf i).derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  have he : deriv (fun s => ∑ i, f i s) =ᶠ[𝓝 t] (fun s => ∑ i, deriv (f i) s) := by
    have ha : ∀ᶠ s in 𝓝 t, ∀ i, ContDiffAt ℝ 1 (f i) s :=
      Filter.eventually_all.mpr fun i =>
        ((hf i).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [ha] with s hs
    exact deriv_fun_sum fun i _ => (hs i).differentiableAt (by simp)
  exact hh.congr_of_eventuallyEq he

/-- The second derivative along a straight line is the genuine Fréchet
Hessian evaluated twice on that direction. -/
theorem spectralChart_line_second_deriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (z v : E) (hf : ContDiffAt ℝ ∞ f z) :
    deriv (deriv (fun t : ℝ => f (z + t • v))) 0 =
      fderiv ℝ (fderiv ℝ f) z v v := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v))
      (fderiv ℝ (fderiv ℝ f) z v) 0 :=
    (show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0:ℝ) • v) by
      simpa using hdf).comp_hasDerivAt 0 hline
  have hg := hc.clm_apply (hasDerivAt_const 0 v)
  have hg' : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v) v)
      (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
    simpa using hg
  have he : deriv (fun t : ℝ => f (z + t • v)) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ f (z + t • v) v) := by
    have ha := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
      simpa using hline.continuousAt.tendsto
    have hb : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 f (z + t • v) := ht.eventually ha
    filter_upwards [hb] with t ht
    exact (ht.differentiableAt (by simp)).deriv_comp_add_smul
  exact he.deriv_eq.trans hg'.deriv

/-- Complexification commutes with the second derivative of a smooth real
curve, with no imaginary-component assumption supplied by the caller. -/
theorem spectralChart_second_deriv_ofReal (f : ℝ → ℝ) (t : ℝ)
    (hf : ContDiffAt ℝ ∞ f t) :
    deriv (deriv (fun s => (f s : ℂ))) t = ((deriv (deriv f) t : ℝ) : ℂ) := by
  have he : deriv (fun s => (f s : ℂ)) =ᶠ[𝓝 t] (fun s => ((deriv f s : ℝ) : ℂ)) := by
    filter_upwards [(hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with s hs
    exact (hs.differentiableAt (by simp)).hasDerivAt.ofReal_comp.deriv
  have hd := ((hf.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  exact he.deriv_eq.trans hd.ofReal_comp.deriv

end GLNSpde
