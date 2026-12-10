import ISDE.Intertwiners.LaplaceResolvent

/-! Differentiating a strongly continuous contraction semigroup on a
generator graph element, in the time variable used for semigroup comparison. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {P : Time → V →L[ℝ] V}
variable (hC : ∀ t x, ‖P t x‖ ≤ ‖x‖)
variable (hCont : ∀ x, Continuous (fun t => P t x))
variable (hAdd : ∀ s t, P (s+t) = (P s).comp (P t))

include hC hCont in
theorem tendsto_semigroup_apply {A : Type*} {l : Filter A} {t : A → Time} {s : Time}
    {f : A → V} {g : V} (ht : Tendsto t l (𝓝 s)) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun a => P (t a) (f a)) l (𝓝 (P s g)) := by
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp hf
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp (((hCont g).tendsto s).comp ht)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb (a : A) : ‖P (t a) (f a) - P s g‖ ≤ ‖f a - g‖ + ‖P (t a) g - P s g‖ := by
    have hh := dist_triangle (P (t a) (f a)) (P (t a) g) (P s g)
    simp only [dist_eq_norm, ← map_sub (P (t a))] at hh
    exact hh.trans (add_le_add (hC _ _) le_rfl)
  exact squeeze_zero (fun _ => norm_nonneg _) hb (by simpa only [zero_add, Function.comp_def] using h₁.add h₂)

private theorem tendsto_timeGap_right (s : ℝ) :
    Tendsto (fun t : ℝ => (t-s).toNNReal) (𝓝[>] s) (𝓝[>] (0 : Time)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun t : ℝ => (t-s).toNNReal) := continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const)
    simpa only [sub_self, Real.toNNReal_zero] using (hc.tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi s)] with t ht
    exact Real.toNNReal_pos.mpr (sub_pos.mpr ht)

private theorem tendsto_timeGap_left (s : ℝ) :
    Tendsto (fun t : ℝ => (s-t).toNNReal) (𝓝[<] s) (𝓝[>] (0 : Time)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun t : ℝ => (s-t).toNNReal) := continuous_real_toNNReal.comp
      (continuous_const.sub continuous_id)
    simpa only [sub_self, Real.toNNReal_zero] using (hc.tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Iio s)] with t ht
    exact Real.toNNReal_pos.mpr (sub_pos.mpr ht)

include hAdd in
/-- Right time differentiation of a norm-continuous semigroup orbit. -/
theorem HasGeneratorValue.hasDerivWithinAt_orbit_right {f g : V}
    (h : HasGeneratorValue P f g) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t : ℝ => P t.toNNReal f) (P s.toNNReal g) (Ici s) s := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have hset : Ici s \ {s} = Ioi s := by ext t; simp [lt_iff_le_and_ne]
  rw [hset]
  have hlim := ((P s.toNNReal).continuous.tendsto g).comp (h.comp (tendsto_timeGap_right s))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi s)] with t ht
  have hnt : 0 ≤ t := hs.trans ht.le
  have hgap : s.toNNReal + (t-s).toNNReal = t.toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_add, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hnt,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht.le), add_sub_cancel]
  simp only [Function.comp_def, Real.coe_toNNReal _ (sub_nonneg.mpr ht.le),
    slope_def_module, map_smul, map_sub]
  rw [← ContinuousLinearMap.comp_apply, ← hAdd, hgap]

include hC hCont hAdd in
/-- Two-sided time differentiation at every positive time. -/
theorem HasGeneratorValue.hasDerivAt_orbit {f g : V}
    (h : HasGeneratorValue P f g) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => P t.toNNReal f) (P s.toNNReal g) s := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_, (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp
    (h.hasDerivWithinAt_orbit_right hAdd hs.le).Ioi_of_Ici⟩
  have htime : Tendsto Real.toNNReal (𝓝[<] s) (𝓝 s.toNNReal) :=
    (continuous_real_toNNReal.tendsto s).mono_left nhdsWithin_le_nhds
  have hlim := tendsto_semigroup_apply hC hCont htime (h.comp (tendsto_timeGap_left s))
  refine hlim.congr' ?_
  have hevent : ∀ᶠ t : ℝ in 𝓝[<] s, 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds hs)
  filter_upwards [hevent, self_mem_nhdsWithin (s := Iio s)] with t ht₀ ht
  have hgap : t.toNNReal + (s-t).toNNReal = s.toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_add, Real.coe_toNNReal _ ht₀.le, Real.coe_toNNReal _ hs.le,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)]
    ring
  simp only [Function.comp_def, Real.coe_toNNReal _ (sub_nonneg.mpr ht.le),
    slope_def_module, map_smul, map_sub]
  rw [← ContinuousLinearMap.comp_apply, ← hAdd, hgap, show t-s = -(s-t) by ring, inv_neg,
    neg_smul, ← smul_neg, neg_sub]

include hC hCont hAdd in
/-- Differentiate the finite semigroup run backward in time on a
differentiable curve. The generator is needed only at the evaluation point. -/
theorem hasDerivWithinAt_semigroup_reverse {u : ℝ → V} {s T : ℝ} (hs : s < T)
    {u' Au : V} (hu : HasDerivWithinAt u u' (Ici s) s)
    (hAu : HasGeneratorValue P (u s) Au) :
    HasDerivWithinAt (fun r => P (T-r).toNNReal (u r))
      (P (T-s).toNNReal (u' - Au)) (Ici s) s := by
  have ht : HasDerivAt (fun r : ℝ => T-r) (-1) s := by
    exact (hasDerivAt_id' s).const_sub T
  have hfix := (hAu.hasDerivAt_orbit hC hCont hAdd (sub_pos.mpr hs)).scomp s ht
  have hfix' : HasDerivWithinAt (fun r => P (T-r).toNNReal (u s))
      (-(P (T-s).toNNReal Au)) (Ici s) s := by
    simpa only [Function.comp_def, neg_one_smul] using hfix.hasDerivWithinAt
  have hset : Ici s \ {s} = Ioi s := by ext r; simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hu hfix' ⊢
  have htime : Tendsto (fun r : ℝ => (T-r).toNNReal) (𝓝[>] s) (𝓝 (T-s).toNNReal) := by
    have hh : Continuous (fun r : ℝ => (T-r).toNNReal) :=
      continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
    exact (hh.tendsto s).mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_semigroup_apply hC hCont htime hu).add hfix'
  simp only [← sub_eq_add_neg, ← map_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards with r
  simp only [slope_def_module, map_smul, map_sub]
  module

section Density

variable [CompleteSpace V]
variable (hZero : P 0 = ContinuousLinearMap.id ℝ V)

include hCont hAdd hZero in
/-- Integration over a time interval gives an element of the generator
domain, with generator value equal to the endpoint difference. -/
theorem hasGeneratorValue_timeIntegral (f : V) (r : Time) :
    HasGeneratorValue P (∫ s in 0..(r : ℝ), P s.toNNReal f) (P r f - f) := by
  let u (s : ℝ) := P s.toNNReal f
  have hu : Continuous u := (hCont f).comp continuous_real_toNNReal
  let F (s : ℝ) := ∫ v in (0 : ℝ)..s, u v
  have hF (s : ℝ) : HasDerivAt F (u s) s :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hdiff : HasDerivAt (fun s => F (s+(r : ℝ)) - F s) (P r f-f) 0 := by
    have h := ((hF (r : ℝ)).scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const (r : ℝ))
      (by simp : (r : ℝ) = id 0 + (r : ℝ))).fun_sub (hF 0)
    simpa [u, hZero, Function.comp_def] using h
  have ht := hdiff.tendsto_slope_zero_right.comp tendsto_coe_time_zero_right
  refine ht.congr' ?_
  filter_upwards with t
  have htranslate : P t (F (r : ℝ)) = F ((t : ℝ)+(r : ℝ)) - F (t : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (r : ℝ)) u (t : ℝ)
    rw [zero_add, add_comm (r : ℝ) (t : ℝ)] at hcomp
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hu.intervalIntegrable 0 (t : ℝ)) (hu.intervalIntegrable (t : ℝ) ((t : ℝ)+(r : ℝ)))
    unfold F
    rw [← hadd, add_sub_cancel_left, ← hcomp,
      ← (P t).intervalIntegral_comp_comm (hu.intervalIntegrable 0 _)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le r.coe_nonneg] at hs
    change P t (P s.toNNReal f) = P (s+(t : ℝ)).toNNReal f
    rw [Real.toNNReal_add hs.1 t.coe_nonneg, Real.toNNReal_coe, add_comm s.toNNReal,
      hAdd, ContinuousLinearMap.comp_apply]
  simp only [Function.comp_def, zero_add, F, intervalIntegral.integral_same, sub_zero]
  change _ = (t : ℝ)⁻¹ • (P t (F r) - F r)
  rw [htranslate]

include hCont hAdd hZero in
theorem denseRange_generatorResolvent (R : GeneratorResolvent P 1) : DenseRange R.map := by
  intro f
  let F (s : ℝ) := ∫ t in (0 : ℝ)..s, P t.toNNReal f
  have hu : Continuous (fun t : ℝ => P t.toNNReal f) :=
    (hCont f).comp continuous_real_toNNReal
  have hF : HasDerivAt F f 0 := by
    simpa only [Real.toNNReal_zero, hZero, ContinuousLinearMap.id_apply] using
      (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
        (hu.intervalIntegrable 0 0) hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt)
  have hlim := hF.tendsto_slope_zero_right.comp tendsto_coe_time_zero_right
  simp only [zero_add, show F 0 = 0 by simp [F], sub_zero, Function.comp_def] at hlim
  apply mem_closure_of_tendsto hlim
  filter_upwards with r
  have hgen := (hasGeneratorValue_timeIntegral hCont hAdd hZero f r).smul (r : ℝ)⁻¹
  exact ⟨1 • ((r : ℝ)⁻¹ • F (r : ℝ)) - (r : ℝ)⁻¹ • (P r f-f), R.recover hgen⟩

end Density

end ISDE
