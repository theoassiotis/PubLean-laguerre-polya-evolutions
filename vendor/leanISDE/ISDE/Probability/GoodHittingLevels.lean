import ISDE.State
import LaguerreEvolution.Internal.ClosedExitClockControl
import LaguerreEvolution.Internal.JacobiClosedGapExit
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.LeftRightLim

/-! Good levels for the capped closed hitting clocks used in
arXiv:2408.00717v2, §4.1 and §4.2. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- First encounter with `[r, ∞)`, with default value `T`. -/
noncomputable def cappedUpwardHitTime (T : Time) (r : ℝ) (p : Path ℝ) : Time :=
  boundedClosedExitTime (fun t (a : ℝ × Path ℝ) => a.1 - a.2 t) T (r, p)

/-- First encounter with `(-∞, r]`, with default value `T`. -/
noncomputable def cappedDownwardHitTime (T : Time) (r : ℝ) (p : Path ℝ) : Time :=
  cappedUpwardHitTime T (-r) (-p)

theorem cappedUpwardHitTime_le_cap (T : Time) (r : ℝ) (p : Path ℝ) :
    cappedUpwardHitTime T r p ≤ T := boundedClosedExitTime_le _ _ _

theorem cappedDownwardHitTime_le_cap (T : Time) (r : ℝ) (p : Path ℝ) :
    cappedDownwardHitTime T r p ≤ T := cappedUpwardHitTime_le_cap T (-r) (-p)

theorem cappedUpwardHitTime_prefix (S T : Time) (hST : S ≤ T) (r : ℝ) (p : Path ℝ) :
    cappedUpwardHitTime S r p = min S (cappedUpwardHitTime T r p) :=
  boundedClosedExitTime_prefix (fun t (a : ℝ × Path ℝ) => a.1 - a.2 t) S T hST (r,p)

theorem cappedDownwardHitTime_prefix (S T : Time) (hST : S ≤ T) (r : ℝ) (p : Path ℝ) :
    cappedDownwardHitTime S r p = min S (cappedDownwardHitTime T r p) :=
  cappedUpwardHitTime_prefix S T hST (-r) (-p)

theorem boundedClosedExitTime_eq_cappedUpwardHitTime {Ω : Type*} (X : Ω → Path ℝ)
    (T : Time) (r : ℝ) (w : Ω) :
    boundedClosedExitTime (fun s w => r - X w s) T w = cappedUpwardHitTime T r (X w) := rfl

theorem boundedClosedExitTime_eq_cappedDownwardHitTime {Ω : Type*} (X : Ω → Path ℝ)
    (T : Time) (r : ℝ) (w : Ω) :
    boundedClosedExitTime (fun s w => X w s - r) T w = cappedDownwardHitTime T r (X w) := by
  unfold cappedDownwardHitTime cappedUpwardHitTime boundedClosedExitTime
  simp only [ContinuousMap.neg_apply, neg_sub_neg]

private theorem boundedClosedExitTime_le_of_exit_subset {Ω : Type*} (f g : Time → Ω → ℝ)
    (T : Time) (u v : Ω) (h : ∀ t ≤ T, g t v ≤ 0 → f t u ≤ 0) :
    boundedClosedExitTime f T u ≤ boundedClosedExitTime g T v := by
  unfold boundedClosedExitTime
  apply csInf_le_csInf' ⟨T, Or.inr (mem_singleton T)⟩
  rintro t (ht | hT)
  · exact Or.inl ⟨ht.1, h t ht.1 ht.2⟩
  · exact Or.inr hT

/-- The first exit of the minimum of two sensors is the earlier of their
two capped exits. -/
theorem boundedClosedExitTime_minSensor {Ω : Type*} (f g : Time → Ω → ℝ)
    (T : Time) (w : Ω) :
    boundedClosedExitTime (fun t w => min (f t w) (g t w)) T w =
      min (boundedClosedExitTime f T w) (boundedClosedExitTime g T w) := by
  apply le_antisymm
  · exact le_min
      (boundedClosedExitTime_le_of_exit_subset _ f T w w (fun t _ h => (min_le_left _ _).trans h))
      (boundedClosedExitTime_le_of_exit_subset _ g T w w (fun t _ h => (min_le_right _ _).trans h))
  · unfold boundedClosedExitTime
    apply le_csInf ⟨T, Or.inr (mem_singleton T)⟩
    rintro t (⟨ht,hmin⟩ | hT)
    · rcases min_le_iff.mp hmin with hf | hg
      · exact (min_le_left _ _).trans (csInf_le' (Or.inl ⟨ht,hf⟩))
      · exact (min_le_right _ _).trans (csInf_le' (Or.inl ⟨ht,hg⟩))
    · rw [mem_singleton_iff.mp hT]
      exact (min_le_left _ _).trans (csInf_le' (Or.inr (mem_singleton T)))

/-- A continuous sensor that starts nonnegative is zero at its first exit
when that exit occurs strictly before the cap. -/
theorem boundedClosedExitTime_eq_zero_before_cap {Ω : Type*} (f : Time → Ω → ℝ)
    (T : Time) (w : Ω) (hc : Continuous (fun t => f t w)) (h₀ : 0 ≤ f 0 w)
    (h : boundedClosedExitTime f T w < T) : f (boundedClosedExitTime f T w) w = 0 :=
  le_antisymm (boundedClosedExitTime_touch f T w hc h)
    (boundedClosedExitTime_nonneg_through f T w hc h₀ _ le_rfl)

theorem eq_level_at_boundedClosedExitTime_lower {Ω : Type*} (X : Time → Ω → ℝ)
    (T : Time) (r : ℝ) (w : Ω) (hc : Continuous (fun t => X t w)) (h₀ : r ≤ X 0 w)
    (h : boundedClosedExitTime (fun t w => X t w - r) T w < T) :
    X (boundedClosedExitTime (fun t w => X t w - r) T w) w = r :=
  sub_eq_zero.mp (boundedClosedExitTime_eq_zero_before_cap (fun t w => X t w - r) T w
    (hc.sub continuous_const) (sub_nonneg.mpr h₀) h)

theorem lt_level_before_cappedUpwardHitTime (T : Time) (r : ℝ) (p : Path ℝ)
    {t : Time} (ht : t < cappedUpwardHitTime T r p) : p t < r :=
  sub_pos.mp (boundedClosedExitTime_before _ _ _ _ ht)

theorem level_le_at_cappedUpwardHitTime (T : Time) (r : ℝ) (p : Path ℝ)
    (h : cappedUpwardHitTime T r p < T) : r ≤ p (cappedUpwardHitTime T r p) :=
  sub_nonpos.mp (boundedClosedExitTime_touch (fun t (a : ℝ × Path ℝ) => a.1 - a.2 t)
    T (r,p) (continuous_const.sub p.continuous) h)

theorem level_lt_before_cappedDownwardHitTime (T : Time) (r : ℝ) (p : Path ℝ)
    {t : Time} (ht : t < cappedDownwardHitTime T r p) : r < p t := by
  simpa using lt_level_before_cappedUpwardHitTime T (-r) (-p) ht

theorem le_level_at_cappedDownwardHitTime (T : Time) (r : ℝ) (p : Path ℝ)
    (h : cappedDownwardHitTime T r p < T) : p (cappedDownwardHitTime T r p) ≤ r := by
  simpa only [cappedDownwardHitTime, ContinuousMap.neg_apply, neg_le_neg_iff] using
    level_le_at_cappedUpwardHitTime T (-r) (-p) h

theorem eq_level_at_cappedDownwardHitTime (T : Time) (r : ℝ) (p : Path ℝ)
    (h₀ : r ≤ p 0) (h : cappedDownwardHitTime T r p < T) : p (cappedDownwardHitTime T r p) = r := by
  have he := boundedClosedExitTime_eq_cappedDownwardHitTime (id : Path ℝ → Path ℝ) T r p
  change boundedClosedExitTime (fun t (q : Path ℝ) => q t - r) T p = cappedDownwardHitTime T r p at he
  rw [← he] at h ⊢
  exact eq_level_at_boundedClosedExitTime_lower (fun t (q : Path ℝ) => q t) T r p p.continuous h₀ h

private theorem cappedUpwardHitTime_le_of_hit_subset (T : Time) (r s : ℝ) (p q : Path ℝ)
    (h : ∀ t ≤ T, s ≤ q t → r ≤ p t) :
    cappedUpwardHitTime T r p ≤ cappedUpwardHitTime T s q :=
  boundedClosedExitTime_le_of_exit_subset (fun t (a : ℝ × Path ℝ) => a.1 - a.2 t) _ T (r,p) (s,q)
    (fun t ht hh => sub_nonpos.mpr (h t ht (sub_nonpos.mp hh)))

theorem monotone_cappedUpwardHitTime (T : Time) (p : Path ℝ) :
    Monotone (fun r => cappedUpwardHitTime T r p) :=
  fun r s hrs => cappedUpwardHitTime_le_of_hit_subset T r s p p fun _ _ h => hrs.trans h

theorem antitone_cappedDownwardHitTime (T : Time) (p : Path ℝ) :
    Antitone (fun r => cappedDownwardHitTime T r p) :=
  fun _ _ h => monotone_cappedUpwardHitTime T (-p) (neg_le_neg h)

/-- On a prefix ending strictly before the cap, the hitting event is
exactly the event of reaching the closed half-line somewhere on that prefix. -/
theorem cappedUpwardHitTime_le_iff (T : Time) (r : ℝ) (p : Path ℝ) {t : Time} (ht : t < T) :
    cappedUpwardHitTime T r p ≤ t ↔ ∃ s ≤ t, r ≤ p s := by
  constructor
  · intro hp
    exact ⟨_, hp, level_le_at_cappedUpwardHitTime T r p (hp.trans_lt ht)⟩
  · rintro ⟨s, hs, hp⟩
    have hm : s ∈ ({v : Time | v ≤ T ∧ r - p v ≤ 0} ∪ {T}) :=
      Or.inl ⟨hs.trans ht.le, sub_nonpos.mpr hp⟩
    exact (csInf_le ⟨0, fun _ _ => bot_le⟩ hm).trans hs

theorem cappedDownwardHitTime_le_iff (T : Time) (r : ℝ) (p : Path ℝ) {t : Time} (ht : t < T) :
    cappedDownwardHitTime T r p ≤ t ↔ ∃ s ≤ t, p s ≤ r := by
  simpa only [cappedDownwardHitTime, ContinuousMap.neg_apply, neg_le_neg_iff] using
    cappedUpwardHitTime_le_iff T (-r) (-p) ht

/-- The capped upper hitting time of an adapted continuous sensor is an
exact stopping time in the same filtration. -/
theorem isStoppingTime_cappedUpwardHitTime {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (X : Ω → Path ℝ)
    (hX : StronglyAdapted ℱ (fun t w => X w t)) (T : Time) (r : ℝ) :
    IsStoppingTime ℱ (fun w => (cappedUpwardHitTime T r (X w) : WithTop Time)) := by
  let f (t : Time) (w : Ω) := r - X w t
  intro t
  by_cases ht : t < T
  · have he : {w | (cappedUpwardHitTime T r (X w) : WithTop Time) ≤ t} = closedPrefixEvent f t := by
      ext w
      rw [closedPrefixEvent_iff f t w (continuous_const.sub (X w).continuous)]
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, cappedUpwardHitTime_le_iff T r (X w) ht, f, sub_nonpos]
    rw [he]
    exact closedPrefixEvent_measurable ℱ f (fun s => stronglyMeasurable_const.sub (hX s)) t
  · have he : {w | (cappedUpwardHitTime T r (X w) : WithTop Time) ≤ t} = univ := by
      ext w
      simpa only [mem_ofPred_eq, WithTop.coe_le_coe, mem_univ, iff_true] using
        (cappedUpwardHitTime_le_cap T r (X w)).trans (le_of_not_gt ht)
    rw [he]
    exact @MeasurableSet.univ _ (ℱ t)

theorem isStoppingTime_cappedDownwardHitTime {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (X : Ω → Path ℝ)
    (hX : StronglyAdapted ℱ (fun t w => X w t)) (T : Time) (r : ℝ) :
    IsStoppingTime ℱ (fun w => (cappedDownwardHitTime T r (X w) : WithTop Time)) :=
  isStoppingTime_cappedUpwardHitTime ℱ (fun w => -X w) (fun t => (hX t).neg) T (-r)

/-- Joint measurability of the threshold and the continuous sample path. -/
theorem measurable_cappedUpwardHitTime_joint (T : Time) :
    Measurable (fun a : ℝ × Path ℝ => cappedUpwardHitTime T a.1 a.2) := by
  let f (t : Time) (a : ℝ × Path ℝ) := a.1 - a.2 t
  apply measurable_of_Iic
  intro t
  by_cases ht : t < T
  · have he : (fun a : ℝ × Path ℝ => cappedUpwardHitTime T a.1 a.2) ⁻¹' Iic t =
        closedPrefixEvent f t := by
      ext a
      rw [closedPrefixEvent_iff f t a (continuous_const.sub a.2.continuous)]
      change cappedUpwardHitTime T a.1 a.2 ≤ t ↔ ∃ s ≤ t, a.1 - a.2 s ≤ 0
      simpa only [sub_nonpos] using cappedUpwardHitTime_le_iff T a.1 a.2 ht
    rw [he]
    simp only [closedPrefixEvent, ofPred_forall, ofPred_exists]
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_lt (measurable_fst.sub ((ContinuousMap.measurable_eval _).comp measurable_snd))
      measurable_const
  · have he : (fun a : ℝ × Path ℝ => cappedUpwardHitTime T a.1 a.2) ⁻¹' Iic t = univ := by
      ext a
      simp [show cappedUpwardHitTime T a.1 a.2 ≤ t from
        (cappedUpwardHitTime_le_cap T a.1 a.2).trans (le_of_not_gt ht)]
    exact he ▸ MeasurableSet.univ

theorem measurable_cappedUpwardHitTime (T : Time) (r : ℝ) :
    Measurable (cappedUpwardHitTime T r) :=
  (measurable_cappedUpwardHitTime_joint T).comp (measurable_const.prodMk measurable_id)

theorem measurable_cappedDownwardHitTime_joint (T : Time) :
    Measurable (fun a : ℝ × Path ℝ => cappedDownwardHitTime T a.1 a.2) :=
  (measurable_cappedUpwardHitTime_joint T).comp (measurable_fst.neg.prodMk measurable_snd.neg)

theorem measurable_cappedDownwardHitTime (T : Time) (r : ℝ) :
    Measurable (cappedDownwardHitTime T r) :=
  (measurable_cappedDownwardHitTime_joint T).comp (measurable_const.prodMk measurable_id)

/-- Uniform perturbation of the sensor on `[0,T]` brackets the perturbed
clock by two levels of the reference sensor. -/
theorem cappedUpwardHitTime_sandwich (T : Time) (r ε : ℝ) (p q : Path ℝ)
    (h : ∀ t ≤ T, dist (p t) (q t) ≤ ε) :
    cappedUpwardHitTime T (r - ε) p ≤ cappedUpwardHitTime T r q ∧
      cappedUpwardHitTime T r q ≤ cappedUpwardHitTime T (r + ε) p := by
  constructor
  · apply cappedUpwardHitTime_le_of_hit_subset
    intro t ht hq
    have hd := (abs_le.mp (by simpa only [Real.dist_eq] using h t ht)).1
    linarith
  · apply cappedUpwardHitTime_le_of_hit_subset
    intro t ht hp
    have hd := (abs_le.mp (by simpa only [Real.dist_eq] using h t ht)).2
    linarith

/-- Continuity in the threshold along a reference sample path gives
compact-open continuity of its capped hitting time in the path argument. -/
theorem continuousAt_cappedUpwardHitTime_of_level (T : Time) (r : ℝ) (p : Path ℝ)
    (h : ContinuousAt (fun a => (cappedUpwardHitTime T a p : ℝ)) r) :
    ContinuousAt (cappedUpwardHitTime T r) p := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp h ε hε
  have hδ' : 0 < δ/2 := half_pos hδ
  have hminus : dist (r - δ/2) r < δ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ']
    linarith
  have hplus : dist (r + δ/2) r < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ']
    linarith
  have hm := hclose hminus
  have hp := hclose hplus
  rw [Real.dist_eq, abs_lt] at hm hp
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_id (x := 𝓝 p)) (Icc 0 T) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (δ/2) hδ'] with q hq
  obtain ⟨h₁,h₂⟩ := cappedUpwardHitTime_sandwich T r (δ/2) p q
    (fun t ht => (hq t ⟨bot_le, ht⟩).le)
  rw [NNReal.dist_eq, abs_lt]
  exact ⟨hm.1.trans_le (sub_le_sub_right (NNReal.coe_le_coe.mpr h₁) _),
    (sub_le_sub_right (NNReal.coe_le_coe.mpr h₂) _).trans_lt hp.2⟩

theorem continuousAt_cappedDownwardHitTime_of_level (T : Time) (r : ℝ) (p : Path ℝ)
    (h : ContinuousAt (fun a => (cappedDownwardHitTime T a p : ℝ)) r) :
    ContinuousAt (cappedDownwardHitTime T r) p := by
  have hu : ContinuousAt (fun a => (cappedUpwardHitTime T a (-p) : ℝ)) (-r) := by
    have h' : ContinuousAt (fun a => (cappedDownwardHitTime T a p : ℝ)) (-(-r)) := by
      simpa only [neg_neg] using h
    simpa only [Function.comp_def, cappedDownwardHitTime, neg_neg] using
      h'.comp (continuous_neg.continuousAt (x := -r))
  exact (continuousAt_cappedUpwardHitTime_of_level T (-r) (-p) hu).comp continuous_neg.continuousAt

private theorem tendsto_sub_level (r : ℝ) :
    Tendsto (fun n : ℕ => r - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] r) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact Eventually.of_forall fun n => sub_lt_self r (by positivity : 0 < 1 / ((n : ℝ) + 1))

private theorem tendsto_add_level (r : ℝ) :
    Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] r) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [add_zero] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact Eventually.of_forall fun n => lt_add_of_pos_right r (by positivity : 0 < 1 / ((n : ℝ) + 1))

section Law

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
variable (X : Ω → Path ℝ) (hX : AEMeasurable X μ)

private noncomputable def meanCappedUpwardHitTime (T : Time) (r : ℝ) : ℝ :=
  ∫ w, (cappedUpwardHitTime T r (X w) : ℝ) ∂μ

include hX

omit [IsFiniteMeasure μ] in
private theorem aemeasurable_coe_cappedUpwardHitTime (T : Time) (r : ℝ) :
    AEMeasurable (fun w => (cappedUpwardHitTime T r (X w) : ℝ)) μ :=
  measurable_coe_nnreal_real.comp_aemeasurable
    ((measurable_cappedUpwardHitTime T r).comp_aemeasurable hX)

private theorem integrable_coe_cappedUpwardHitTime (T : Time) (r : ℝ) :
    Integrable (fun w => (cappedUpwardHitTime T r (X w) : ℝ)) μ := by
  apply (integrable_const (T : ℝ)).mono' (aemeasurable_coe_cappedUpwardHitTime μ X hX T r).aestronglyMeasurable
  exact Eventually.of_forall fun w => by
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (cappedUpwardHitTime_le_cap T r (X w))

private theorem monotone_meanCappedUpwardHitTime (T : Time) :
    Monotone (meanCappedUpwardHitTime μ X T) := by
  intro r s h
  exact integral_mono_ae (integrable_coe_cappedUpwardHitTime μ X hX T r)
    (integrable_coe_cappedUpwardHitTime μ X hX T s)
    (Eventually.of_forall fun w => NNReal.coe_le_coe.mpr (monotone_cappedUpwardHitTime T (X w) h))

private theorem ae_continuousAt_cappedUpwardHitTime_level_of_mean (T : Time) (r : ℝ)
    (h : ContinuousAt (meanCappedUpwardHitTime μ X T) r) :
    ∀ᵐ w ∂μ, ContinuousAt (fun s => (cappedUpwardHitTime T s (X w) : ℝ)) r := by
  let f (s : ℝ) (w : Ω) := (cappedUpwardHitTime T s (X w) : ℝ)
  let L (w : Ω) := Function.leftLim (fun s => f s w) r
  let R (w : Ω) := Function.rightLim (fun s => f s w) r
  have hmon (w : Ω) : Monotone (fun s => f s w) :=
    fun _ _ h => NNReal.coe_le_coe.mpr (monotone_cappedUpwardHitTime T (X w) h)
  have hL : AEMeasurable L μ := aemeasurable_of_tendsto_metrizable_ae'
    (fun n => aemeasurable_coe_cappedUpwardHitTime μ X hX T (r - 1 / ((n : ℝ) + 1)))
    (Eventually.of_forall fun w => ((hmon w).tendsto_leftLim r).comp (tendsto_sub_level r))
  have hR : AEMeasurable R μ := aemeasurable_of_tendsto_metrizable_ae'
    (fun n => aemeasurable_coe_cappedUpwardHitTime μ X hX T (r + 1 / ((n : ℝ) + 1)))
    (Eventually.of_forall fun w => ((hmon w).tendsto_rightLim r).comp (tendsto_add_level r))
  have hLR (w : Ω) : L w ≤ R w := (hmon w).leftLim_le_rightLim le_rfl
  have hL0 (w : Ω) : 0 ≤ L w :=
    (NNReal.coe_nonneg _).trans ((hmon w).le_leftLim (sub_lt_self r zero_lt_one))
  have hRT (w : Ω) : R w ≤ T := ((hmon w).rightLim_le (lt_add_one r)).trans
    (NNReal.coe_le_coe.mpr (cappedUpwardHitTime_le_cap T (r + 1) (X w)))
  have hiL : Integrable L μ := (integrable_const (T : ℝ)).mono' hL.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hL0 w)]; exact (hLR w).trans (hRT w))
  have hiR : Integrable R μ := (integrable_const (T : ℝ)).mono' hR.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg ((hL0 w).trans (hLR w))]; exact hRT w)
  have hEL : meanCappedUpwardHitTime μ X T r ≤ ∫ w, L w ∂μ := by
    apply le_of_tendsto' (h.tendsto.comp (tendsto_nhdsWithin_iff.mp (tendsto_sub_level r)).1)
    intro n
    exact integral_mono_ae (integrable_coe_cappedUpwardHitTime μ X hX T _) hiL
      (Eventually.of_forall fun w => (hmon w).le_leftLim (sub_lt_self r (by positivity)))
  have hER : (∫ w, R w ∂μ) ≤ meanCappedUpwardHitTime μ X T r := by
    apply ge_of_tendsto' (h.tendsto.comp (tendsto_nhdsWithin_iff.mp (tendsto_add_level r)).1)
    intro n
    exact integral_mono_ae hiR (integrable_coe_cappedUpwardHitTime μ X hX T _)
      (Eventually.of_forall fun w => (hmon w).rightLim_le (lt_add_of_pos_right r (by positivity)))
  have hle : L ≤ᵐ[μ] R := Eventually.of_forall hLR
  have he : L =ᵐ[μ] R := (integral_eq_iff_of_ae_le hiL hiR hle).mp
    (le_antisymm (integral_mono_ae hiL hiR hle) (hER.trans hEL))
  exact he.mono fun w hw => (hmon w).continuousAt_iff_leftLim_eq_rightLim.mpr hw

/-- Except at countably many thresholds, almost every realized path has
continuous threshold-to-clock map at that threshold. -/
theorem countable_bad_cappedUpwardHitTime_levels (T : Time) :
    {r : ℝ | ¬ (∀ᵐ w ∂μ, ContinuousAt (fun s => (cappedUpwardHitTime T s (X w) : ℝ)) r)}.Countable :=
  (monotone_meanCappedUpwardHitTime μ X hX T).countable_not_continuousAt.mono
    fun r hr h => hr (ae_continuousAt_cappedUpwardHitTime_level_of_mean μ X hX T r h)

/-- For all thresholds outside a countable set, capped upward hitting
times are continuous in the path argument almost surely. -/
theorem countable_bad_cappedUpwardHitTime_paths (T : Time) :
    {r : ℝ | ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedUpwardHitTime T r) (X w))}.Countable := by
  apply (countable_bad_cappedUpwardHitTime_levels μ X hX T).mono
  intro r hr
  change ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedUpwardHitTime T r) (X w)) at hr
  change ¬ (∀ᵐ w ∂μ, ContinuousAt (fun s => (cappedUpwardHitTime T s (X w) : ℝ)) r)
  intro h
  exact hr (h.mono fun w hw => continuousAt_cappedUpwardHitTime_of_level T r (X w) hw)

theorem countable_bad_cappedDownwardHitTime_paths (T : Time) :
    {r : ℝ | ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime T r) (X w))}.Countable := by
  let Y := fun w => -X w
  have hY : AEMeasurable Y μ := continuous_neg.measurable.comp_aemeasurable hX
  apply ((countable_bad_cappedUpwardHitTime_paths μ Y hY T).preimage (neg_injective)).mono
  intro r hr
  change ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime T r) (X w)) at hr
  change ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedUpwardHitTime T (-r)) (Y w))
  intro h
  apply hr
  filter_upwards [h] with w hw
  change ContinuousAt (cappedUpwardHitTime T (-r)) (-X w) at hw
  have hn : ContinuousAt (fun p : Path ℝ => -p) (X w) := continuous_neg.continuousAt
  exact ContinuousAt.comp (f := fun p : Path ℝ => -p) hw hn

/-- A level can be chosen in any nonempty open interval to work for both
directions and for a countable family of deterministic caps. -/
theorem exists_good_cappedHitTime_level_Ioo {ι : Type*} [Countable ι] (T : ι → Time)
    {a b : ℝ} (hab : a < b) : ∃ r ∈ Ioo a b, ∀ᵐ w ∂μ, ∀ j,
      ContinuousAt (cappedUpwardHitTime (T j) r) (X w) ∧
      ContinuousAt (cappedDownwardHitTime (T j) r) (X w) := by
  let B (j : ι) := {r : ℝ | ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedUpwardHitTime (T j) r) (X w))} ∪
    {r : ℝ | ¬ (∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime (T j) r) (X w))}
  have hB : (⋃ j, B j).Countable := countable_iUnion fun j =>
    (countable_bad_cappedUpwardHitTime_paths μ X hX (T j)).union
      (countable_bad_cappedDownwardHitTime_paths μ X hX (T j))
  obtain ⟨r, hr, hgood⟩ := (hB.dense_compl ℝ).inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨r, hr, ae_all_iff.mpr fun j => ?_⟩
  have hj : r ∉ B j := fun h => hgood (mem_iUnion.mpr ⟨j,h⟩)
  have hup : ∀ᵐ w ∂μ, ContinuousAt (cappedUpwardHitTime (T j) r) (X w) := by
    by_contra hn
    exact hj (Or.inl hn)
  have hdown : ∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime (T j) r) (X w) := by
    by_contra hn
    exact hj (Or.inr hn)
  exact hup.and hdown

/-- Good levels give almost-sure simultaneous capped-clock convergence
for each pathwise coupling in the compact-open topology. -/
theorem exists_cappedHitTime_tendsto_Ioo {ι : Type*} [Countable ι] (T : ι → Time)
    {a b : ℝ} (hab : a < b) (Xn : ℕ → Ω → Path ℝ)
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => Xn n w) atTop (𝓝 (X w))) :
    ∃ r ∈ Ioo a b, ∀ᵐ w ∂μ, ∀ j,
      Tendsto (fun n => cappedUpwardHitTime (T j) r (Xn n w)) atTop
        (𝓝 (cappedUpwardHitTime (T j) r (X w))) ∧
      Tendsto (fun n => cappedDownwardHitTime (T j) r (Xn n w)) atTop
        (𝓝 (cappedDownwardHitTime (T j) r (X w))) := by
  obtain ⟨r, hr, hgood⟩ := exists_good_cappedHitTime_level_Ioo μ X hX T hab
  exact ⟨r, hr, (h.and hgood).mono fun w ⟨hw, hgw⟩ j =>
    ⟨(hgw j).1.tendsto.comp hw, (hgw j).2.tendsto.comp hw⟩⟩

/-- Lower levels decreasing to zero and upper levels increasing to infinity,
with a single full-measure event for the selected levels and caps. -/
theorem exists_good_cappedHitTime_sequences {ι : Type*} [Countable ι] (T : ι → Time) :
    ∃ a R : ℕ → ℝ,
      (∀ m, 0 < a m ∧ a m < 1 ∧ 0 < R m) ∧ StrictAnti a ∧ StrictMono R ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      ∀ᵐ w ∂μ, ∀ m j, ContinuousAt (cappedDownwardHitTime (T j) (a m)) (X w) ∧
        ContinuousAt (cappedUpwardHitTime (T j) (R m)) (X w) := by
  have ha (m : ℕ) : (1 : ℝ) / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hR (m : ℕ) : (m : ℝ) < (m : ℝ) + 1 := lt_add_of_pos_right _ zero_lt_one
  choose a ha_mem ha_good using fun m => exists_good_cappedHitTime_level_Ioo μ X hX T (ha m)
  choose R hR_mem hR_good using fun m => exists_good_cappedHitTime_level_Ioo μ X hX T (hR m)
  have ha_pos (m : ℕ) : 0 < a m := (by positivity : 0 < 1 / ((m : ℝ) + 2)).trans (ha_mem m).1
  have hR_pos (m : ℕ) : 0 < R m := (Nat.cast_nonneg m).trans_lt (hR_mem m).1
  refine ⟨a,R,fun m => ⟨ha_pos m, (ha_mem m).2.trans_le ?_, hR_pos m⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · apply strictAnti_nat_of_succ_lt
    intro m
    apply (ha_mem (m+1)).2.trans_le
    rw [Nat.cast_succ, show ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 by ring]
    exact (ha_mem m).1.le
  · apply strictMono_nat_of_lt_succ
    intro m
    exact (hR_mem m).2.trans_le (by simpa [Nat.cast_succ] using (hR_mem (m+1)).1.le)
  · exact squeeze_zero (fun m => (ha_pos m).le) (fun m => (ha_mem m).2.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact tendsto_atTop_mono (fun m => (hR_mem m).1.le) tendsto_natCast_atTop_atTop
  · filter_upwards [ae_all_iff.mpr ha_good, ae_all_iff.mpr hR_good] with w haw hRw m j
    exact ⟨(haw m j).2, (hRw m j).1⟩

end Law

/-- Stop a continuous path at a finite clock, extending it constantly
after that clock. -/
def stopPathAtTime {E : Type*} [TopologicalSpace E] (p : Path E) (t : Time) : Path E :=
  ⟨fun s => p (min s t), p.continuous.comp (continuous_id.min continuous_const)⟩

@[simp] theorem stopPathAtTime_apply {E : Type*} [TopologicalSpace E]
    (p : Path E) (t s : Time) : stopPathAtTime p t s = p (min s t) := rfl

/-- Simultaneous compact-open convergence and convergence of bounded stop
times imply compact-open convergence of the stopped paths. -/
theorem continuous_stopPathAtTime {E : Type*} [TopologicalSpace E] :
    Continuous (fun a : Path E × Time => stopPathAtTime a.1 a.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.fst.eval (continuous_snd.min continuous_fst.snd)

theorem tendsto_stopPathAtTime {E α : Type*} [TopologicalSpace E] {l : Filter α}
    {p : α → Path E} {p₀ : Path E} {t : α → Time} {t₀ : Time}
    (hp : Tendsto p l (𝓝 p₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun n => stopPathAtTime (p n) (t n)) l (𝓝 (stopPathAtTime p₀ t₀)) :=
  (continuous_stopPathAtTime.tendsto (p₀,t₀)).comp (hp.prodMk_nhds ht)

end ISDE
