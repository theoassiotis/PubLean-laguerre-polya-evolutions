module

public import GLNSpde.Draft.Processes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Logarithms on positive windows after an absolutely continuous
integrating-factor transformation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology

namespace GLNSpde
open Draft

private theorem log_lipschitzOn_Ici {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith (Real.toNNReal (1 / δ)) Real.log (Ici δ) := by
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le _ _ (convex_Ici δ)
  · intro x hx
    exact (Real.hasDerivAt_log (hδ.trans_le hx).ne').differentiableAt
  · intro x hx
    have hxpos := hδ.trans_le (show δ ≤ x from hx)
    have hderiv := Real.hasDerivAt_log hxpos.ne'
    apply NNReal.coe_le_coe.mp
    simp only [hderiv.deriv, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
      one_div, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    exact inv_anti₀ hδ hx

/-- If a positive scalar path becomes absolutely continuous after applying
its geometric Brownian integrating factor, its log satisfies the
additive equation on that window. This is a deterministic identity. -/
theorem log_of_multiplicativeFactor_on_window
    (p w a : Time → ℝ) (hp : Continuous p) (hw : Continuous w) (T : Time)
    (hpos : ∀ t ≤ T, 0 < p t)
    (ha : IntervalIntegrable (fun r : ℝ => a r.toNNReal) volume 0 (T : ℝ))
    (heq : ∀ t ≤ T, p t * Real.exp (-w t + (t : ℝ) / 2) - p 0 * Real.exp (-w 0) =
      timeIntegral (fun r => Real.exp (-w r + (r : ℝ) / 2) * a r) t) :
    IntervalIntegrable (fun r : ℝ => a r.toNNReal / p r.toNNReal - 1 / 2) volume 0 (T : ℝ) ∧
      Real.log (p T) - Real.log (p 0) -
        timeIntegral (fun r => a r / p r - 1 / 2) T = w T - w 0 := by
  let E (r : Time) := Real.exp (-w r + (r : ℝ) / 2)
  let g (r : ℝ) := E r.toNNReal * a r.toNNReal
  let v (r : ℝ) := p 0 * E 0 + ∫ s in (0 : ℝ)..r, g s
  have hE : Continuous E := Real.continuous_exp.comp (hw.neg.add (NNReal.continuous_coe.div_const _))
  have hg : IntervalIntegrable g volume 0 (T : ℝ) :=
    ha.continuousOn_mul (hE.comp continuous_real_toNNReal).continuousOn
  have hn (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : (r.toNNReal : Time) ≤ T :=
    Real.toNNReal_le_iff_le_coe.mpr hr.2
  have hE0 : E 0 = Real.exp (-w 0) := by simp [E]
  have hv (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : v r = p r.toNNReal * E r.toNNReal := by
    have h := heq r.toNNReal (hn r hr)
    change p r.toNNReal * E r.toNNReal - p 0 * Real.exp (-w 0) =
      (∫ s in (0 : ℝ)..(r.toNNReal : ℝ), g s) at h
    rw [Real.coe_toNNReal _ hr.1, ← hE0] at h
    dsimp [v]
    linarith only [h]
  have hvpos (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : 0 < v r := by
    rw [hv r hr]
    exact mul_pos (hpos _ (hn r hr)) (Real.exp_pos _)
  have hvAC : AbsolutelyContinuousOnInterval v 0 (T : ℝ) := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => p 0 * E 0) 0 (T : ℝ) := by
      simpa only [AbsolutelyContinuousOnInterval, sub_self, dist_self, Finset.sum_const_zero] using
        (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ)) _ (𝓝 0))
    exact hconst.fun_add (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hvct := hvAC.continuousOn
  rw [uIcc_of_le T.coe_nonneg] at hvct
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr T.coe_nonneg) hvct
  let δ := v r₀
  have hδ : 0 < δ := hvpos _ hr₀
  have hlogAC : AbsolutelyContinuousOnInterval (Real.log ∘ v) 0 (T : ℝ) :=
    (log_lipschitzOn_Ici hδ).comp_absolutelyContinuousOnInterval
      (by rw [uIcc_of_le T.coe_nonneg]; exact fun r hr => hmin hr) hvAC
  have hA : IntervalIntegrable (fun r : ℝ => a r.toNNReal / p r.toNNReal) volume 0 (T : ℝ) := by
    have hc : ContinuousOn (fun r : ℝ => (p r.toNNReal)⁻¹) (uIcc 0 (T : ℝ)) := by
      apply ContinuousOn.inv₀ (hp.comp continuous_real_toNNReal).continuousOn
      rw [uIcc_of_le T.coe_nonneg]
      exact fun r hr => (hpos _ (hn r hr)).ne'
    simpa only [div_eq_mul_inv] using ha.mul_continuousOn hc
  have hFTC := hlogAC.integral_deriv_eq_sub
  have hprim : (∫ r in (0 : ℝ)..(T : ℝ), deriv (Real.log ∘ v) r) =
      ∫ r in (0 : ℝ)..(T : ℝ), a r.toNNReal / p r.toNNReal := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with r hd hr
    have hru := uIoc_subset_uIcc hr
    have hr' : r ∈ Icc 0 (T : ℝ) := uIcc_of_le T.coe_nonneg ▸ hru
    have hV : HasDerivAt v (g r) r := (hd hru 0 left_mem_uIcc).const_add _
    have hL := (Real.hasDerivAt_log (hvpos r hr').ne').comp r hV
    rw [hL.deriv, hv r hr']
    dsimp only [g]
    have hne : E r.toNNReal ≠ 0 := Real.exp_ne_zero _
    field_simp [ne_of_gt (hpos _ (hn r hr')), hne]
  rw [hprim] at hFTC
  have hlog (t : Time) (ht : t ≤ T) : (Real.log ∘ v) (t : ℝ) =
      Real.log (p t) + (-w t + (t : ℝ) / 2) := by
    rw [Function.comp_apply, hv _ ⟨t.coe_nonneg, by exact_mod_cast ht⟩, Real.toNNReal_coe,
      Real.log_mul (hpos t ht).ne' (Real.exp_ne_zero _), Real.log_exp]
  have hAt := hlog T le_rfl
  have hA0 := hlog 0 (bot_le : (0 : Time) ≤ T)
  simp only [NNReal.coe_zero, zero_div, add_zero] at hA0
  rw [hAt, hA0] at hFTC
  refine ⟨hA.sub intervalIntegrable_const, ?_⟩
  rw [timeIntegral, intervalIntegral.integral_sub hA intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  linarith only [hFTC]

end GLNSpde
