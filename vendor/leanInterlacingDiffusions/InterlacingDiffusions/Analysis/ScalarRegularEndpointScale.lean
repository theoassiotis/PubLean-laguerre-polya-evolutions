module

public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits
public import InterlacingDiffusions.Analysis.ScalarDiffusionFeller
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact scale and speed limits at a finite regular end. The Feller-test
conclusions use the actual Appendix integrands. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions

private theorem continuousOn_compact_primitive {f : ℝ → ℝ} {l u c : ℝ}
    (hlu : l ≤ u) (hc : c ∈ Icc l u) (hf : ContinuousOn f (Icc l u)) :
    ContinuousOn (fun x => ∫ y in c..x, f y) (Icc l u) := by
  rw [← uIcc_of_le hlu] at hc hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval' hf.intervalIntegrable hc

/-- Scale and speed densities and primitives use their original integral
formulas through the selected endpoint, with a common compact anchor. -/
theorem ScalarRegularEndpointLimits.continuousOn_scale_speed_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {e l u c k : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l u \ {e} ⊆ I) (hlu : l ≤ u) (hc : c ∈ Icc l u) (hk : 0 < k) :
    ContinuousOn (scalarScaleDensity a b c k) (Icc l u) ∧
    ContinuousOn (scalarSpeedDensity a b c k) (Icc l u) ∧
    ContinuousOn (scalarScalePrimitive a b c k) (Icc l u) ∧
    ContinuousOn (scalarSpeedPrimitive a b c k) (Icc l u) := by
  obtain ⟨hA, hB⟩ := D.continuousOn_compact R hdom
  have hPos := D.positive_on_compact R hdom
  have hRatio := hB.div hA (fun x hx => (hPos x hx).ne')
  have hs : ContinuousOn (scalarScaleDensity a b c k) (Icc l u) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_compact_primitive hlu hc hRatio).neg)
  have hm : ContinuousOn (scalarSpeedDensity a b c k) (Icc l u) :=
    continuousOn_const.div (hA.mul hs) (fun x hx =>
      (mul_pos (hPos x hx) (scalarScaleDensity_pos a b c hk x)).ne')
  exact ⟨hs, hm, continuousOn_compact_primitive hlu hc hs, continuousOn_compact_primitive hlu hc hm⟩

/-- The scale density has the actual strictly positive interior limit
at the selected endpoint. This is the scale input used in Proposition 5.6. -/
theorem ScalarRegularEndpointLimits.scaleDensity_tendsto_endpoint
    {a b : ℝ → ℝ} {I : Set ℝ} {l u c k : ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I) (hc : c ∈ Icc l u) (hk : 0 < k) :
    let e := if isLower then l else u
    Tendsto (scalarScaleDensity a b c k) (𝓝[I] e) (𝓝 (scalarScaleDensity a b c k e)) ∧
      0 < scalarScaleDensity a b c k e := by
  let e := if isLower then l else u
  have hs := (D.continuousOn_scale_speed_compact R hdom hlu.le hc hk).1
  have he : e ∈ Icc l u := by
    cases isLower
    · exact ⟨hlu.le, le_rfl⟩
    · exact ⟨le_rfl, hlu.le⟩
  have hmem : ∀ᶠ y in 𝓝[I] e, y ∈ Icc l u := by
    cases isLower
    · have hl : l ∈ I := hdom ⟨⟨le_rfl, hlu.le⟩, fun hm => hlu.ne (mem_singleton_iff.mp hm)⟩
      change ∀ᶠ y in 𝓝[I] u, y ∈ Icc l u
      filter_upwards [self_mem_nhdsWithin (s := I) (a := u),
        (eventually_gt_nhds hlu).filter_mono (nhdsWithin_le_nhds (s := I))] with y hy hly
      have hyu : y < u := by
        by_contra! huy
        exact D.endpoint_outside (R.ordConnected.out hl hy ⟨hlu.le, huy⟩)
      exact ⟨hly.le, hyu.le⟩
    · have hu : u ∈ I := hdom ⟨⟨hlu.le, le_rfl⟩, fun hm => hlu.ne' (mem_singleton_iff.mp hm)⟩
      change ∀ᶠ y in 𝓝[I] l, y ∈ Icc l u
      filter_upwards [self_mem_nhdsWithin (s := I) (a := l),
        (eventually_lt_nhds hlu).filter_mono (nhdsWithin_le_nhds (s := I))] with y hy hyu
      have hly : l < y := by
        by_contra! hyl
        exact D.endpoint_outside (R.ordConnected.out hy hu ⟨hyl, hlu.le⟩)
      exact ⟨hly.le, hyu.le⟩
  have hId : Tendsto id (𝓝[I] e) (𝓝[Icc l u] e) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hmem⟩
  exact ⟨(hs e he).tendsto.comp hId, scalarScaleDensity_pos a b c hk e⟩

private theorem lintegral_ofReal_lt_top_of_continuousOn_compact
    {f : ℝ → ℝ} {l u : ℝ} {D : Set ℝ} (hD : MeasurableSet D) (hdom : D ⊆ Icc l u)
    (hf : ContinuousOn f (Icc l u)) : (∫⁻ y in D, ENNReal.ofReal (f y)) < ∞ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hDfin : volume D < ∞ := (measure_mono hdom).trans_lt isCompact_Icc.measure_lt_top
  calc
    _ ≤ ∫⁻ _ in D, ENNReal.ofReal M := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hD (μ := (volume : Measure ℝ))] with x hx
      apply ENNReal.ofReal_le_ofReal
      exact (le_abs_self _).trans (hM x (hdom hx))
    _ < ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin

/-- At the selected finite regular endpoint both of the Appendix's scale
and speed tests are finite on its actual compact segment. A right endpoint
uses increments from the interior anchor towards that end. -/
theorem ScalarRegularEndpointLimits.feller_integrals_finite_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {l u c k x : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (isLower : Bool)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l ≤ u)
    (hc : c ∈ Icc l u) (hk : 0 < k)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJI : J ⊆ Icc l u) :
    (∫⁻ y in J, ENNReal.ofReal (
      (if isLower then scalarScalePrimitive a b c k x - scalarScalePrimitive a b c k y
        else scalarScalePrimitive a b c k y - scalarScalePrimitive a b c k x) *
      scalarSpeedDensity a b c k y)) < ∞ ∧
    (∫⁻ y in J, ENNReal.ofReal (
      (if isLower then scalarSpeedPrimitive a b c k x - scalarSpeedPrimitive a b c k y
        else scalarSpeedPrimitive a b c k y - scalarSpeedPrimitive a b c k x) *
      scalarScaleDensity a b c k y)) < ∞ := by
  obtain ⟨hs, hm, hS, hM⟩ := D.continuousOn_scale_speed_compact R hdom hlu hc hk
  cases isLower
  · exact ⟨lintegral_ofReal_lt_top_of_continuousOn_compact hJ hJI ((hS.sub continuousOn_const).mul hm),
      lintegral_ofReal_lt_top_of_continuousOn_compact hJ hJI ((hM.sub continuousOn_const).mul hs)⟩
  · exact ⟨lintegral_ofReal_lt_top_of_continuousOn_compact hJ hJI ((continuousOn_const.sub hS).mul hm),
      lintegral_ofReal_lt_top_of_continuousOn_compact hJ hJI ((continuousOn_const.sub hM).mul hs)⟩

end InterlacingDiffusions
