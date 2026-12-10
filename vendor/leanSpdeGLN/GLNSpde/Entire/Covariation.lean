module

public import GLNSpde.Entire.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The removable spectral diagonal for the bilinear complex bracket of
an arbitrary entire function, used in (10)–(11) and limit passages. -/

@[expose] public section

open MeasureTheory

namespace GLNSpde

open Draft

/-- The deleted spectral denominator in (10) is replaced by the integral
along the straight segment from `w` to `z`. -/
theorem covariationDensity_eq_segmentIntegral (f : Entire) (z w : ℂ) :
    covariationDensity f.1 z w =
      z * w * ∫ r in (0 : ℝ)..1,
        (deriv f.1 (w + r * (z - w)) * deriv f.1 w -
          f.1 w * deriv₂ f.1 (w + r * (z - w))) := by
  by_cases hz : z = w
  · subst w
    rw [covariationDensity, ite_eq_left rfl]
    simp [pow_two]
  let u (r : ℝ) := w + (r : ℂ) * (z - w)
  let g (a : ℂ) := f.1 a * deriv f.1 w - f.1 w * deriv f.1 a
  let D (a : ℂ) := deriv f.1 a * deriv f.1 w - f.1 w * deriv₂ f.1 a
  have hd (a : ℂ) : HasDerivAt g (D a) a := by
    have h₁ := ((f.2 a).hasDerivAt).mul_const (deriv f.1 w)
    have h₂ := (((entireDeriv f).2 a).hasDerivAt).const_mul (f.1 w)
    exact h₁.fun_sub h₂
  have hu (r : ℝ) : HasDerivAt u (z - w) r := by
    have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [one_mul] using (hr.mul_const (z - w)).const_add w
  have hFTC (r : ℝ) : HasDerivAt (g ∘ u) ((z - w) * D (u r)) r := by
    simpa only [smul_eq_mul] using (hd (u r)).scomp r (hu r)
  have hcont : Continuous (fun r => D (u r)) := by
    have hc : Continuous u := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (((entireDeriv f).1.continuous.comp hc).mul continuous_const).sub
      (continuous_const.mul ((entireDeriv (entireDeriv f)).1.continuous.comp hc))
  have hint : IntervalIntegrable (fun r => (z - w) * D (u r)) volume 0 1 :=
    (continuous_const.mul hcont).intervalIntegrable _ _
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hFTC r) hint
  rw [intervalIntegral.integral_const_mul] at heq
  have hval : g (u 1) - g (u 0) = g z := by
    have h₁ : u 1 = z := by simp [u]
    have h₀ : u 0 = w := by simp [u]
    rw [h₁, h₀]
    simp [g]
  change (z - w) * (∫ r in (0 : ℝ)..1, D (u r)) = g (u 1) - g (u 0) at heq
  rw [hval] at heq
  rw [covariationDensity, ite_eq_right hz]
  change z * w / (z - w) * g z = z * w * ∫ r in (0 : ℝ)..1, D (u r)
  rw [← heq]
  field_simp [sub_ne_zero.mpr hz]

/-- The entire-function bracket density is jointly continuous in the
function and both spectral variables, including on the diagonal. -/
theorem continuous_covariationDensity_entire :
    Continuous (fun p : Entire × ℂ × ℂ => covariationDensity p.1.1 p.2.1 p.2.2) := by
  simp_rw [covariationDensity_eq_segmentIntegral]
  refine ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)).mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let A := Entire × ℂ × ℂ
  have hw : Continuous (fun q : A × ℝ => q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hz : Continuous (fun q : A × ℝ => q.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous (fun q : A × ℝ => q.1.2.2 + (q.2 : ℂ) * (q.1.2.1 - q.1.2.2)) :=
    hw.add ((Complex.continuous_ofReal.comp continuous_snd).mul (hz.sub hw))
  have hf : Continuous (fun q : A × ℝ => q.1.1) :=
    continuous_fst.comp continuous_fst
  have heval (u : A × ℝ → ℂ) (hc : Continuous u) :
      Continuous (fun q : A × ℝ => q.1.1.1 (u q)) :=
    continuous_entire_eval.comp (hf.prodMk hc)
  have hd (u : A × ℝ → ℂ) (hc : Continuous u) :
      Continuous (fun q : A × ℝ => deriv q.1.1.1 (u q)) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp hf).prodMk hc)
  have h₂ : Continuous (fun q : A × ℝ => deriv₂ q.1.1.1
      (q.1.2.2 + (q.2 : ℂ) * (q.1.2.1 - q.1.2.2))) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp hf).prodMk hu)
  exact ((hd _ hu).mul (hd _ hw)).sub ((heval _ hw).mul h₂)

end GLNSpde
