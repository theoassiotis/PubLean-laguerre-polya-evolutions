module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
A normalized continuous logarithm is locally determined by its exponential.
The analytic uniqueness consequences apply to the real parameter and complex
coefficient series used in the finite-theta characteristic function argument.
-/
@[expose] public section
open Filter
open scoped Topology
namespace OrbitalBeta.Foundations

/-- Exponentials of continuous functions normalized to zero determine the same local function. -/
theorem eventuallyEq_of_exp_eventuallyEq_zero {X : Type*} [TopologicalSpace X]
    {x : X} {f g : X → ℂ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hf0 : f x = 0) (hg0 : g x = 0)
    (hexp : (fun y => Complex.exp (f y)) =ᶠ[𝓝 x] (fun y => Complex.exp (g y))) :
    f =ᶠ[𝓝 x] g := by
  have hfIm : Tendsto (fun y => (f y).im) (𝓝 x) (𝓝 (0 : ℝ)) := by
    have hcomp := Complex.continuous_im.continuousAt.comp hf
    change Tendsto (fun y => (f y).im) (𝓝 x) (𝓝 ((f x).im)) at hcomp
    simpa only [hf0, Complex.zero_im] using hcomp
  have hgIm : Tendsto (fun y => (g y).im) (𝓝 x) (𝓝 (0 : ℝ)) := by
    have hcomp := Complex.continuous_im.continuousAt.comp hg
    change Tendsto (fun y => (g y).im) (𝓝 x) (𝓝 ((g x).im)) at hcomp
    simpa only [hg0, Complex.zero_im] using hcomp
  have hstrip : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [hfIm.eventually hstrip, hgIm.eventually hstrip, hexp] with y hfy hgy hey
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi hfy.1 hfy.2.le hgy.1 hgy.2.le hey

/-- Real-parameter analytic logarithms with equal exponentials have identical formal series. -/
theorem hasFPowerSeriesAt_eq_of_exp_eventuallyEq_zero {f g : ℝ → ℂ}
    {p q : FormalMultilinearSeries ℝ ℝ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hexp : (fun x => Complex.exp (f x)) =ᶠ[𝓝 0] (fun x => Complex.exp (g x))) : p = q :=
  hp.eq_formalMultilinearSeries_of_eventually hq
    (eventuallyEq_of_exp_eventuallyEq_zero hp.continuousAt hq.continuousAt hf0 hg0 hexp)

/-- Scalar coefficient sequences agree when their normalized analytic exponentials agree locally. -/
theorem coefficients_eq_of_exp_eventuallyEq_zero {f g : ℝ → ℂ} {c d : ℕ → ℂ}
    (hc : HasFPowerSeriesAt f (fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)) 0)
    (hd : HasFPowerSeriesAt g (fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (d n)) 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hexp : (fun x => Complex.exp (f x)) =ᶠ[𝓝 0] (fun x => Complex.exp (g x))) : c = d := by
  have hseries := hasFPowerSeriesAt_eq_of_exp_eventuallyEq_zero hc hd hf0 hg0 hexp
  funext n
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℂ => p n (fun _ => 1)) hseries
  simpa using hcoeff

end OrbitalBeta.Foundations
