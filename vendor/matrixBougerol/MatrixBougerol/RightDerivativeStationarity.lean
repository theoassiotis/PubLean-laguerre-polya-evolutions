module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Deterministic half-line time calculus. Vanishing continuous-at-zero
integral increments give a genuine zero right derivative, hence constancy.
Continuity of the increment integrand in the base time is not required.
No stochastic stationarity or semigroup conclusion is assumed or asserted. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace MatrixBougerol.RightDerivativeStationarity

/-- The zero right-derivative version of the fundamental integral estimate.
Only right continuity at zero is needed, not local measurability or an
unnecessary full continuity assumption on the increment integrand. -/
theorem hasDerivWithinAt_zero_of_integral_increments
    (J A : ℝ → ℝ) (t : ℝ)
    (hA : ContinuousWithinAt A (Ici 0) 0) (hA0 : A 0 = 0)
    (hinc : ∀ h : ℝ, 0 ≤ h → J (t+h)-J t = ∫ r in Ioc 0 h, A r) :
    HasDerivWithinAt J 0 (Ici t) t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hAδ⟩ := Metric.continuousWithinAt_iff.mp hA ε hε
  have he : ∀ᶠ x in 𝓝[Ici t] t, x < t+δ :=
    (eventually_lt_nhds (show t < t+δ by linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,he] with x hx hxδ
  have hx0 : 0 ≤ x-t := sub_nonneg.mpr hx
  have hb : ∀ r ∈ Ioc 0 (x-t), ‖A r‖ ≤ ε := by
    intro r hr
    have hd : dist r 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1.le]
      linarith only [hr.2,hxδ]
    have h := hAδ (show r ∈ Ici 0 from hr.1.le) hd
    simpa only [hA0,dist_zero_right] using h.le
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioc 0 (x-t)) measure_Ioc_lt_top hb
  rw [Real.volume_real_Ioc_of_le hx0,sub_zero] at hi
  have htx : t+(x-t) = x := by ring
  have hJI := hinc (x-t) hx0
  rw [htx] at hJI
  simpa only [smul_zero,sub_zero,hJI,Real.norm_of_nonneg hx0] using hi

/-- Actual zero right derivatives on a continuous real half-line force
constancy, using the checked one-sided mean-value theorem. -/
theorem constant_of_zero_right_derivatives
    (J : ℝ → ℝ) (hJ : ContinuousOn J (Ici 0))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt J 0 (Ici t) t) :
    ∀ t : ℝ, 0 ≤ t → J t = J 0 := by
  intro t ht
  exact constant_of_has_deriv_right_zero
    (hJ.mono (fun _ h => h.1))
    (fun x hx => hderiv x hx.1) t ⟨ht,le_rfl⟩

/-- A family of actual integral increments with continuous zero initial
integrands makes a continuous half-line function constant. -/
theorem constant_of_integral_increments
    (J : ℝ → ℝ) (A : ℝ → ℝ → ℝ) (hJ : ContinuousOn J (Ici 0))
    (hA : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (A t) (Ici 0) 0)
    (hA0 : ∀ t : ℝ, 0 ≤ t → A t 0 = 0)
    (hinc : ∀ t : ℝ, 0 ≤ t → ∀ h : ℝ, 0 ≤ h →
      J (t+h)-J t = ∫ r in Ioc 0 h, A t r) :
    ∀ t : ℝ, 0 ≤ t → J t = J 0 :=
  constant_of_zero_right_derivatives J hJ (fun t ht =>
    hasDerivWithinAt_zero_of_integral_increments J (A t) t (hA t ht) (hA0 t ht) (hinc t ht))

/-- Direct nonnegative-time form. Each A_t need only be continuous at its
own zero; no continuity with respect to t, bound, or derivative premise is
supplied. This is deterministic calculus, not a kernel-invariance axiom. -/
theorem constant_of_nnreal_integral_increments
    (J : ℝ≥0 → ℝ) (A : ℝ≥0 → ℝ≥0 → ℝ) (hJ : Continuous J)
    (hA : ∀ t, ContinuousAt (A t) 0) (hA0 : ∀ t, A t 0 = 0)
    (hinc : ∀ t h, J (t+h)-J t = ∫ r in Ioc (0:ℝ) (h:ℝ), A t r.toNNReal) :
    ∀ t, J t = J 0 := by
  have h := constant_of_integral_increments
    (fun x : ℝ => J x.toNNReal) (fun t r : ℝ => A t.toNNReal r.toNNReal)
    (hJ.comp continuous_real_toNNReal).continuousOn
    (fun t _ => by
      have hc := hA t.toNNReal
      rw [← Real.toNNReal_zero] at hc
      exact (hc.comp continuous_real_toNNReal.continuousAt).continuousWithinAt)
    (fun t _ => by simpa only [Real.toNNReal_zero] using hA0 t.toNNReal)
    (fun t ht h hh => by
      simpa only [Real.toNNReal_add ht hh,Real.toNNReal_of_nonneg hh,NNReal.coe_mk] using
        hinc t.toNNReal h.toNNReal)
  intro t
  simpa only [Real.toNNReal_coe,Real.toNNReal_zero] using h t t.coe_nonneg

end MatrixBougerol.RightDerivativeStationarity
