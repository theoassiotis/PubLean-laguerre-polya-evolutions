module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The actual speed measure is locally finite on its open state interval.
Density approximation takes place there, even when the extended measure
has infinite mass arbitrarily close to an endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {a b : ℝ → ℝ} {I : Set ℝ} {c k : ℝ}

theorem scalarSpeedMeasure_compl_eq_zero (R : ScalarDiffusionRegularOn a b I) :
    scalarSpeedMeasure a b I c k Iᶜ = 0 := by
  rw [scalarSpeedMeasure, withDensity_apply _ R.isOpen.measurableSet.compl]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem R.isOpen.measurableSet.compl] with x hx
  rw [scalarSpeedWeight, indicator_of_notMem (show x ∉ I from hx), ENNReal.ofReal_zero]
  rfl

theorem scalarSpeedMeasure_lt_top_of_compact (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hk : 0 < k) {D : Set ℝ} (hD : IsCompact D) (hI : D ⊆ I) :
    scalarSpeedMeasure a b I c k D < ∞ := by
  have hi := ((R.speedDensity_continuousOn hc hk).mono hI).integrableOn_compact (μ := volume) hD
  rw [scalarSpeedMeasure, withDensity_apply _ hD.measurableSet]
  have he : (∫⁻ x in D, ENNReal.ofReal (scalarSpeedWeight a b I c k x)) =
      ∫⁻ x in D, ‖scalarSpeedDensity a b c k x‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [scalarSpeedWeight, indicator_of_mem (hI hx), Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (R.speedDensity_pos hk (hI hx)).le]
  rw [he]
  exact hi.hasFiniteIntegral

/-- The positive speed density has the same null sets as Lebesgue measure
restricted to the open source interval. -/
theorem volume_restrict_absolutelyContinuous_scalarSpeedMeasure
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) :
    volume.restrict I ≪ scalarSpeedMeasure a b I c k := by
  let ν := scalarSpeedMeasure a b I c k
  have hν : ν.restrict I = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R))
  have hw := scalarSpeedWeight_measurable R hc hk
  have hRestr : volume.restrict I ≪ (volume.restrict I).withDensity
      (fun y => ENNReal.ofReal (scalarSpeedWeight a b I c k y)) := by
    refine withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with y hy
    rw [scalarSpeedWeight, indicator_of_mem hy]
    exact ENNReal.ofReal_ne_zero_iff.mpr (R.speedDensity_pos hk hy)
  have he : (volume.restrict I).withDensity (fun y => ENNReal.ofReal (scalarSpeedWeight a b I c k y)) = ν := by
    rw [← restrict_withDensity R.isOpen.measurableSet]
    exact hν
  change volume.restrict I ≪ ν
  rwa [← he]

private theorem speed_subtype_map (R : ScalarDiffusionRegularOn a b I) :
    Measure.map Subtype.val ((scalarSpeedMeasure a b I c k).comap (Subtype.val : I → ℝ)) =
      scalarSpeedMeasure a b I c k := by
  rw [map_comap_subtype_coe R.isOpen.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R))

/-- Nonnegative integrable densities relative to the speed measure can
be approximated in (L^1) by bounded functions continuous at every
interior point, with their values outside the state interval set to zero. -/
theorem exists_speed_nonnegative_approximation (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hk : 0 < k)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable f (scalarSpeedMeasure a b I c k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ I, ContinuousAt g x) ∧ (∃ C ≥ 0, ∀ x, ‖g x‖ ≤ C) ∧
      Integrable g (scalarSpeedMeasure a b I c k) ∧
      (∫ x, ‖f x-g x‖ ∂scalarSpeedMeasure a b I c k) ≤ δ := by
  classical
  let ν := scalarSpeedMeasure a b I c k
  let μ := ν.comap (Subtype.val : I → ℝ)
  have hMap : Measure.map Subtype.val μ = ν := speed_subtype_map R
  let : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨l,u,_,hJ,hJI⟩ := exists_Icc_mem_subset_of_mem_nhds (R.isOpen.mem_nhds x.property)
    refine ⟨Subtype.val ⁻¹' Icc l u, continuous_subtype_val.continuousAt.preimage_mem_nhds hJ, ?_⟩
    rw [← Measure.map_apply measurable_subtype_coe measurableSet_Icc, hMap]
    exact scalarSpeedMeasure_lt_top_of_compact R hc hk isCompact_Icc hJI
  have hfi' : Integrable (f ∘ (Subtype.val : I → ℝ)) μ :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp
      (hMap.symm ▸ hfi)
  obtain ⟨q,hq,hqi⟩ := hfi'.exists_boundedContinuous_integral_sub_le hδ
  let qpos (z : I) := max (q z) 0
  have hqc : Continuous qpos := q.continuous.max continuous_const
  let g (x : ℝ) := if h : x ∈ I then qpos ⟨x,h⟩ else 0
  have hg : Measurable g := hqc.measurable.dite measurable_const R.isOpen.measurableSet
  have h0 (x : ℝ) : 0 ≤ g x := by
    by_cases h : x ∈ I <;> simp [g, h, qpos]
  have hG (z : I) : g z.val = qpos z := dif_pos z.property
  have hgO : ContinuousOn g I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z : I => g z.val)
    simp_rw [hG]
    exact hqc
  have hqp (z : I) : ‖qpos z‖ ≤ ‖q z‖ := by
    change ‖max (q z) 0‖ ≤ ‖q z‖
    by_cases h : 0 ≤ q z
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), norm_zero]
      exact norm_nonneg _
  have hgi' : Integrable (g ∘ (Subtype.val : I → ℝ)) μ := by
    refine hqi.norm.mono' (hg.comp measurable_subtype_coe).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simpa only [Function.comp_apply, hG] using hqp z
  have hgi : Integrable g ν := by
    rw [← hMap]
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr hgi'
  refine ⟨g,hg,h0,fun x hx => hgO.continuousAt (R.isOpen.mem_nhds hx),⟨‖q‖,norm_nonneg _,?_⟩,hgi,?_⟩
  · intro x
    by_cases hx : x ∈ I
    · rw [show g x = qpos ⟨x,hx⟩ from dif_pos hx]
      exact (hqp ⟨x,hx⟩).trans (q.norm_coe_le_norm _)
    · rw [show g x = 0 from dif_neg hx, norm_zero]
      exact norm_nonneg _
  · change (∫ x, ‖f x-g x‖ ∂ν) ≤ δ
    have hm : Measurable (fun x => ‖f x - g x‖) := (hf.sub hg).norm
    rw [← hMap, integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable]
    refine (integral_mono (hfi'.sub hgi').norm (hfi'.sub hqi).norm (fun z => ?_)).trans hq
    change ‖f z.val - g z.val‖ ≤ ‖f z.val - q z‖
    rw [hG]
    change ‖f z.val - max (q z) 0‖ ≤ ‖f z.val - q z‖
    by_cases h : 0 ≤ q z
    · rw [max_eq_left h]
    · have hz := (le_of_not_ge h : q z ≤ 0)
      rw [max_eq_right hz, sub_zero, Real.norm_of_nonneg (hf0 _),
        Real.norm_of_nonneg (sub_nonneg.mpr (hz.trans (hf0 _)))]
      linarith

end InterlacingDiffusions.Stochastic.ScalarStartLaw
