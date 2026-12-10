module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Integral Gronwall comparison for continuous nonnegative functions.
Differentiation is applied to the actual integral majorant, not the input. -/

public section

open Set MeasureTheory

namespace LaguerreGeneral.Internal

lemma continuous_volterra_le_exp (f : ℝ → ℝ) (hf : Continuous f) (A c T : ℝ)
    (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ f t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, f t ≤ A+c*(∫ s in (0 : ℝ)..t,f s)) :
    ∀ t ∈ Icc (0 : ℝ) T, f t ≤ A*Real.exp (c*t) := by
  let v := fun t : ℝ => A+c*(∫ s in (0 : ℝ)..t,f s)
  have hv' (t : ℝ) : HasDerivAt v (c*f t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_mul c).const_add A
  have hvn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ v t := by
    exact add_nonneg hA (mul_nonneg hc (intervalIntegral.integral_nonneg ht.1
      (fun s hs => hn s ⟨hs.1,hs.2.trans ht.2⟩)))
  have hv0 : v 0=A := by simp only [v,intervalIntegral.integral_same,mul_zero,add_zero]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=v) (f':=fun t => c*f t) (δ:=A) (K:=c) (ε:=0) (a:=0) (b:=T)
    (continuous_iff_continuousAt.mpr (fun t => (hv' t).continuousAt)).continuousOn
    (fun t _ => (hv' t).hasDerivWithinAt)
    (by rw [hv0,Real.norm_eq_abs,abs_of_nonneg hA])
    (by
      intro t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc (hn t ⟨ht.1,ht.2.le⟩)),
        Real.norm_eq_abs,abs_of_nonneg (hvn t ⟨ht.1,ht.2.le⟩),add_zero]
      exact mul_le_mul_of_nonneg_left (hbound t ⟨ht.1,ht.2.le⟩) hc)
  intro t ht
  calc
    _ ≤ v t := hbound t ht
    _ ≤ ‖v t‖ := le_abs_self _
    _ ≤ _ := hgr t ht
    _ = _ := by rw [gronwallBound_ε0,sub_zero]

end LaguerreGeneral.Internal
