module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Portmanteau for bounded tests continuous at almost every point under
the limiting law. This allows stopping functionals in weak martingale tests. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GLNSpde

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
  {μ : ProbabilityMeasure Ω} {μN : ℕ → ProbabilityMeasure Ω}

/-- Continuous mapping at almost every point of the limiting distribution. -/
theorem tendsto_map_of_ae_continuousAt {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (hμ : Tendsto μN atTop (𝓝 μ)) {f : Ω → E}
    (hf : Measurable f) (hcont : ∀ᵐ p ∂(μ : Measure Ω), ContinuousAt f p) :
    Tendsto (fun n => (μN n).map f) atTop (𝓝 (μ.map f)) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  simp_rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hF.measurableSet]
  have hclose : (μ : Measure Ω) (closure (f ⁻¹' F)) = (μ : Measure Ω) (f ⁻¹' F) := by
    apply measure_congr
    filter_upwards [hcont] with p hp
    apply propext
    refine ⟨fun h => ?_, fun h => subset_closure h⟩
    have : NeBot (𝓝[f ⁻¹' F] p) := mem_closure_iff_nhdsWithin_neBot.mp h
    change f p ∈ F
    exact hF.mem_of_tendsto (b := 𝓝[f ⁻¹' F] p)
      (hp.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  calc
    _ ≤ limsup (fun n => (μN n : Measure Ω) (closure (f ⁻¹' F))) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n => measure_mono subset_closure)
    _ ≤ (μ : Measure Ω) (closure (f ⁻¹' F)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_closure
    _ = _ := hclose

/-- The bounded real-test form of the continuous mapping result. -/
theorem tendsto_integral_of_weak_of_ae_continuousAt
    (hμ : Tendsto μN atTop (𝓝 μ)) {f : Ω → ℝ} (hf : Measurable f)
    (hcont : ∀ᵐ p ∂(μ : Measure Ω), ContinuousAt f p)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ p, ‖f p‖ ≤ C) :
    Tendsto (fun n => ∫ p, f p ∂(μN n : Measure Ω)) atTop (𝓝 (∫ p, f p ∂(μ : Measure Ω))) := by
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-C) (min C x)) (continuous_const.max (continuous_const.min continuous_id)) C
    (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hg (x : Ω) : g (f x) = f x := by
    have h := abs_le.mp (Real.norm_eq_abs (f x) ▸ hb x)
    change max (-C) (min C (f x)) = f x
    rw [min_eq_right h.2, max_eq_right h.1]
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_map_of_ae_continuousAt hμ hf hcont) g
  simp_rw [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable
    g.continuous.measurable.aestronglyMeasurable, hg] at h
  exact h

end GLNSpde
