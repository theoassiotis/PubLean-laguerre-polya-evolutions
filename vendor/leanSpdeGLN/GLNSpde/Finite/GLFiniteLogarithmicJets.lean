module

public import GLNSpde.Finite.GLFiniteLogarithmicCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Real scalar Itô test functions for a fixed nonreal spectral point. -/

@[expose] public section

namespace GLNSpde

/-- One term of the logarithmic derivative, viewed as an observation of a
real particle coordinate. -/
noncomputable def glLogParticleObservation (z : ℂ) (x : ℝ) : ℂ :=
  -(x : ℂ) / (1 - z * (x : ℂ))

theorem contDiff_glLogParticleObservation (z : ℂ) (hz : z.im ≠ 0)
    (Q : ℂ →L[ℝ] ℝ) : ContDiff ℝ 2 (fun x : ℝ => Q (glLogParticleObservation z x)) := by
  unfold glLogParticleObservation
  have hX : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hDen : ContDiff ℝ 2 (fun x : ℝ => 1 - z * (x : ℂ)) :=
    contDiff_const.sub (contDiff_const.mul hX)
  simp only [div_eq_mul_inv]
  exact Q.contDiff.comp (hX.neg.mul (hDen.inv (fun x => one_sub_mul_ofReal_ne_zero x hz)))

private theorem hasDerivAt_realProjection {φ : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (h : HasDerivAt φ d (x : ℂ)) (Q : ℂ →L[ℝ] ℝ) :
    HasDerivAt (fun y : ℝ => Q (φ (y : ℂ))) (Q d) x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hcomp : HasDerivAt (fun y : ℝ => φ (y : ℂ)) d x := by
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using h.scomp x hx
  simpa [ContinuousLinearMap.toSpanSingleton, Function.comp_def] using
    (Q.hasFDerivAt.comp x hcomp.hasFDerivAt).hasDerivAt

theorem glLogParticleObservation_jets (z : ℂ) (hz : z.im ≠ 0)
    (Q : ℂ →L[ℝ] ℝ) (x : ℝ) :
    deriv (fun y : ℝ => Q (glLogParticleObservation z y)) x = Q (-1 / (1 - z * (x : ℂ))^2) ∧
    iteratedDeriv 2 (fun y : ℝ => Q (glLogParticleObservation z y)) x =
      Q (-2 * z / (1 - z * (x : ℂ))^3) := by
  have hDen (y : ℂ) : HasDerivAt (fun u : ℂ => 1 - z * u) (-z) y := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul z).const_sub (1 : ℂ)
  have h₁ (y : ℝ) : HasDerivAt (fun u : ℂ => -u / (1 - z * u))
      (-1 / (1 - z * (y : ℂ))^2) (y : ℂ) := by
    convert (hasDerivAt_id (y : ℂ)).neg.fun_div (hDen (y : ℂ))
      (one_sub_mul_ofReal_ne_zero y hz) using 1
    · funext u
      simp [div_eq_mul_inv]
    · simp only [Pi.neg_apply, id_eq]
      ring
  have h₂ : HasDerivAt (fun u : ℂ => -1 / (1 - z * u)^2)
      (-2 * z / (1 - z * (x : ℂ))^3) (x : ℂ) := by
    have hN : (1 - z * (x : ℂ))^2 ≠ 0 := pow_ne_zero 2 (one_sub_mul_ofReal_ne_zero x hz)
    convert (hasDerivAt_const (x : ℂ) (-1 : ℂ)).fun_div ((hDen (x : ℂ)).pow 2) hN using 1
    norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat, zero_mul, zero_sub, Pi.pow_apply]
    field_simp [one_sub_mul_ofReal_ne_zero x hz]
  refine ⟨(hasDerivAt_realProjection (h₁ x) Q).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y : ℝ => Q (glLogParticleObservation z y)) =
      fun y : ℝ => Q (-1 / (1 - z * (y : ℂ))^2) from funext fun y => (hasDerivAt_realProjection (h₁ y) Q).deriv]
  exact (hasDerivAt_realProjection h₂ Q).deriv

theorem continuous_glLogParticleNoise (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun x : ℝ => glLogParticleNoise x z) := by
  unfold glLogParticleNoise
  exact Complex.continuous_ofReal.neg.div
    ((continuous_const.sub (Complex.continuous_ofReal.const_mul z)).pow 2)
    (fun x => pow_ne_zero 2 (one_sub_mul_ofReal_ne_zero x hz))

end GLNSpde
