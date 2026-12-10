module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelWeakElliptic

/-! Joint continuity of a moving integration endpoint on a fixed compact
interior chart. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Bounded continuous parameter dependence and a moving upper endpoint
preserve continuity of the primitive on a fixed compact spatial segment. -/
theorem continuousOn_intervalPrimitive_parameter {α : Type*} [PseudoMetricSpace α]
    {D : Set α} {l r : ℝ} {f : α → ℝ → ℝ} (hf : ContinuousOn (uncurry f) (D ×ˢ Icc l r))
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ t ∈ D, ∀ x ∈ Icc l r, ‖f t x‖ ≤ C) :
    ContinuousOn (fun p : α × ℝ => ∫ x in l..p.2, f p.1 x) (D ×ˢ Icc l r) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  let J := Ioc l r
  let μ := volume.restrict J
  let G (z : D ×ˢ Icc l r) (x : ℝ) := (Iic z.val.2).indicator (f z.val.1) x
  have hG (z : D ×ˢ Icc l r) : (∫ x in l..z.val.2, f z.val.1 x) = ∫ x, G z x ∂μ := by
    change _ = ∫ x in J, (Iic z.val.2).indicator (f z.val.1) x
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le z.property.2.1]
    simp only [J,Ioc_inter_Iic,inf_eq_right.mpr z.property.2.2]
  change Tendsto (fun z : D ×ˢ Icc l r => ∫ x in l..z.val.2, f z.val.1 x) (𝓝 p)
    (𝓝 (∫ x in l..p.val.2, f p.val.1 x))
  simp_rw [hG]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · apply Eventually.of_forall
    intro z
    have hM : ContinuousOn (f z.val.1) J := by
      apply hf.comp (continuous_const.prodMk continuous_id).continuousOn
      intro x hx
      exact ⟨z.property.1,Ioc_subset_Icc_self hx⟩
    exact (hM.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Iic
  · apply Eventually.of_forall
    intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases h : x ∈ Iic z.val.2
    · simpa only [G,indicator_of_mem h] using hB z.val.1 z.property.1 x (Ioc_subset_Icc_self hx)
    · simpa only [G,indicator_of_notMem h,norm_zero] using hC
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne volume p.val.2)] with x hx hn
    let V (z : D ×ˢ Icc l r) := f z.val.1 x
    have hV : Continuous V := by
      have hP : Continuous (fun z : D ×ˢ Icc l r => (z.val.1,x)) :=
        (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
      exact hf.comp_continuous hP (fun z => ⟨z.property.1,Ioc_subset_Icc_self hx⟩)
    have hz : Continuous (fun z : D ×ˢ Icc l r => z.val.2) := continuous_snd.comp continuous_subtype_val
    rcases lt_or_gt_of_ne hn with hLt | hGt
    · have hh : ∀ᶠ z in 𝓝 p, x < z.val.2 := hz.continuousAt.tendsto (Ioi_mem_nhds hLt)
      have he : V =ᶠ[𝓝 p] (fun z => G z x) := hh.mono fun z h => (indicator_of_mem (show x ∈ Iic z.val.2 from h.le) _).symm
      simpa only [G,indicator_of_mem (show x ∈ Iic p.val.2 from hLt.le)] using (hV.continuousAt.tendsto.congr' he)
    · have hh : ∀ᶠ z in 𝓝 p, z.val.2 < x := hz.continuousAt.tendsto (Iio_mem_nhds hGt)
      have he : (fun _ : D ×ˢ Icc l r => (0 : ℝ)) =ᶠ[𝓝 p] (fun z => G z x) :=
        hh.mono fun z h => (indicator_of_notMem (show x ∉ Iic z.val.2 from not_le_of_gt h) _).symm
      simpa only [G,indicator_of_notMem (show x ∉ Iic p.val.2 from not_le_of_gt hGt)] using (tendsto_const_nhds.congr' he)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
