import ISDE.Probability.GoodHittingLevels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Passing the two logarithmic exit estimates to the coupled limiting
paths in arXiv:2408.00717v2, §4.1. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE

/-- A particle reaches its lower level strictly before the upper level,
the preceding gap's lower level, and the deterministic cap. -/
def lowerBeforeUpperAndGap (l u δ : ℝ) (T : Time) (x g : Path ℝ) : Prop :=
  cappedDownwardHitTime T l x < min (cappedUpwardHitTime T u x) (cappedDownwardHitTime T δ g)

/-- A relative gap reaches its lower level strictly before the parent
particle's lower level and the deterministic cap. -/
def gapLowerBeforeParticleLower (δ ε : ℝ) (T : Time) (g x : Path ℝ) : Prop :=
  cappedDownwardHitTime T δ g < cappedDownwardHitTime T ε x

/-- The strict clock order implies the event used in the finite
relative-gap bound, including strict protection of the entire prefix. -/
theorem exists_hit_of_gapLowerBeforeParticleLower {δ ε : ℝ} {T : Time} {g x : Path ℝ}
    (h : gapLowerBeforeParticleLower δ ε T g x) :
    ∃ s < T, g s ≤ δ ∧ ∀ r ≤ s, ε < x r := by
  let s := cappedDownwardHitTime T δ g
  have hsT : s < T := h.trans_le (cappedDownwardHitTime_le_cap T ε x)
  exact ⟨s, hsT, le_level_at_cappedDownwardHitTime T δ g hsT,
    fun r hr => level_lt_before_cappedDownwardHitTime T ε x (hr.trans_lt h)⟩

private theorem cappedUpwardHitTime_eq_cap (T : Time) (u : ℝ) (p : Path ℝ)
    (h : ∀ t ≤ T, p t < u) : cappedUpwardHitTime T u p = T := by
  apply le_antisymm (cappedUpwardHitTime_le_cap T u p)
  by_contra! ht
  exact (not_le_of_gt (h _ ht.le)) (level_le_at_cappedUpwardHitTime T u p ht)

private theorem cappedDownwardHitTime_eq_cap (T : Time) (l : ℝ) (p : Path ℝ)
    (h : ∀ t ≤ T, l < p t) : cappedDownwardHitTime T l p = T := by
  apply le_antisymm (cappedDownwardHitTime_le_cap T l p)
  by_contra! ht
  exact (not_le_of_gt (h _ ht.le)) (le_level_at_cappedDownwardHitTime T l p ht)

private theorem exists_upper_level (T : Time) (p : Path ℝ) (b : ℝ) {U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) : ∃ k, b < U k ∧ ∀ t ≤ T, p t < U k := by
  obtain ⟨t, ht, hm⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_isMaxOn
    ⟨0, le_rfl, bot_le⟩ p.continuous.continuousOn
  obtain ⟨k, hk⟩ := (hU.eventually_gt_atTop (max b (p t))).exists
  exact ⟨k, (le_max_left _ _).trans_lt hk,
    fun s hs => ((isMaxOn_iff.mp hm) s ⟨bot_le,hs⟩).trans_lt ((le_max_right _ _).trans_lt hk)⟩

private theorem exists_lower_level (T : Time) (p : Path ℝ) (hp : ∀ t, 0 < p t)
    {b : ℝ} (hb : 0 < b) {L : ℕ → ℝ} (hL : Tendsto L atTop (𝓝 0)) :
    ∃ k, L k < b ∧ ∀ t ≤ T, L k < p t := by
  obtain ⟨t, ht, hm⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_isMinOn
    ⟨0, le_rfl, bot_le⟩ p.continuous.continuousOn
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hL).2 (min b (p t)) (lt_min hb (hp t))).exists
  exact ⟨k, hk.trans_le (min_le_left _ _), fun s hs =>
    (hk.trans_le (min_le_right _ _)).trans_le ((isMinOn_iff.mp hm) s ⟨bot_le,hs⟩)⟩

private theorem tendsto_log_atBot_of_tendsto_zero_of_pos {L : ℕ → ℝ}
    (hL : Tendsto L atTop (𝓝 0)) (hLpos : ∀ m, 0 < L m) :
    Tendsto (fun m => Real.log (L m)) atTop atBot :=
  Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hL, Eventually.of_forall hLpos⟩)

private theorem tendsto_div_log_sub_zero (c u : ℝ) {L : ℕ → ℝ}
    (hL : Tendsto L atTop (𝓝 0)) (hLpos : ∀ m, 0 < L m) :
    Tendsto (fun m => c / (Real.log u - Real.log (L m))) atTop (𝓝 0) := by
  have hlog := tendsto_neg_atBot_atTop.comp (tendsto_log_atBot_of_tendsto_zero_of_pos hL hLpos)
  have h : Tendsto (fun m => Real.log u - Real.log (L m)) atTop atTop :=
    (tendsto_atTop_add_const_left _ (Real.log u) hlog)
  exact h.const_div_atTop c

private theorem tendsto_div_abs_log_zero (c : ℝ) {L : ℕ → ℝ}
    (hL : Tendsto L atTop (𝓝 0)) (hLpos : ∀ m, 0 < L m) :
    Tendsto (fun m => c / |Real.log (L m)|) atTop (𝓝 0) :=
  (tendsto_abs_atBot_atTop.comp (tendsto_log_atBot_of_tendsto_zero_of_pos hL hLpos)).const_div_atTop c

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Portmanteau for strict comparison of two coupled clocks. -/
private theorem real_measure_lt_le_of_ae_tendsto
    {An Bn : ℕ → Ω → Time} {A B : Ω → Time}
    (hAn : ∀ n, AEMeasurable (An n) μ) (hBn : ∀ n, AEMeasurable (Bn n) μ)
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hAt : ∀ᵐ w ∂μ, Tendsto (fun n => An n w) atTop (𝓝 (A w)))
    (hBt : ∀ᵐ w ∂μ, Tendsto (fun n => Bn n w) atTop (𝓝 (B w)))
    {c : ℝ} (h : ∀ᶠ n in atTop, μ.real {w | An n w < Bn n w} ≤ c) :
    μ.real {w | A w < B w} ≤ c := by
  let O : Set (Time × Time) := {q | q.1 < q.2}
  have hO : IsOpen O := isOpen_lt_prod
  have hd := tendstoInDistribution_of_ae_tendsto
    (fun n => (hAn n).prodMk (hBn n)) (hA.prodMk hB)
    ((hAt.and hBt).mono fun w hw => hw.1.prodMk_nhds hw.2)
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hd.tendsto hO
  simp only [ProbabilityMeasure.coe_mk] at hp
  rw [Measure.map_apply_of_aemeasurable (hA.prodMk hB) hO.measurableSet] at hp
  have hm (n : ℕ) : ((μ.map fun w => (An n w, Bn n w)) O) = μ {w | An n w < Bn n w} :=
    Measure.map_apply_of_aemeasurable ((hAn n).prodMk (hBn n)) hO.measurableSet
  simp_rw [hm] at hp
  have hc : 0 ≤ c := by
    obtain ⟨n, hn⟩ := h.exists
    exact measureReal_nonneg.trans hn
  have hbound : ∀ᶠ n in atTop, μ {w | An n w < Bn n w} ≤ ENNReal.ofReal c :=
    h.mono fun n hn => (ofReal_measureReal (μ := μ)).symm.trans_le (ENNReal.ofReal_le_ofReal hn)
  have hfin := hp.trans (liminf_le_of_frequently_le' hbound.frequently)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
  simpa only [O, preimage_ofPred_eq, ENNReal.toReal_ofReal hc, ← Measure.real_def] using he

private theorem measure_eq_zero_of_eventually_small {A : Set Ω} {B : ℕ → Set Ω} {f : ℕ → ℝ}
    (hAB : ∀ᶠ m in atTop, A ⊆ B m) (hB : ∀ᶠ m in atTop, μ.real (B m) ≤ f m)
    (hf : Tendsto f atTop (𝓝 0)) : μ A = 0 := by
  apply (measureReal_eq_zero_iff (μ := μ) (s := A)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto hf
  filter_upwards [hAB, hB] with m hm h'm
  exact (measureReal_mono hm).trans h'm

variable (Xn Gn : ℕ → Ω → Path ℝ) (X G : Ω → Path ℝ)
variable (hmXn : ∀ n, AEMeasurable (Xn n) μ) (hmGn : ∀ n, AEMeasurable (Gn n) μ)
variable (hmX : AEMeasurable X μ) (hmG : AEMeasurable G μ)
variable (hX : ∀ᵐ w ∂μ, Tendsto (fun n => Xn n w) atTop (𝓝 (X w)))
variable (hG : ∀ᵐ w ∂μ, Tendsto (fun n => Gn n w) atTop (𝓝 (G w)))

include hmXn hmGn hmX hmG hX hG

private theorem lowerBeforeUpperAndGap_bound_limit (l u δ : ℝ) (T : Time)
    (hl : ∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime T l) (X w))
    (hu : ∀ᵐ w ∂μ, ContinuousAt (cappedUpwardHitTime T u) (X w))
    (hδ : ∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime T δ) (G w))
    {c : ℝ} (hB : ∀ᶠ n in atTop, μ.real {w | lowerBeforeUpperAndGap l u δ T (Xn n w) (Gn n w)} ≤ c) :
    μ.real {w | lowerBeforeUpperAndGap l u δ T (X w) (G w)} ≤ c := by
  have hM (n : ℕ) : AEMeasurable (fun w => min (cappedUpwardHitTime T u (Xn n w))
      (cappedDownwardHitTime T δ (Gn n w))) μ :=
    ((measurable_cappedUpwardHitTime T u).comp_aemeasurable (hmXn n)).min
      ((measurable_cappedDownwardHitTime T δ).comp_aemeasurable (hmGn n))
  have hM₀ : AEMeasurable (fun w => min (cappedUpwardHitTime T u (X w))
      (cappedDownwardHitTime T δ (G w))) μ :=
    ((measurable_cappedUpwardHitTime T u).comp_aemeasurable hmX).min
      ((measurable_cappedDownwardHitTime T δ).comp_aemeasurable hmG)
  exact real_measure_lt_le_of_ae_tendsto μ
    (fun n => (measurable_cappedDownwardHitTime T l).comp_aemeasurable (hmXn n)) hM
    ((measurable_cappedDownwardHitTime T l).comp_aemeasurable hmX) hM₀
    ((hl.and hX).mono fun _ hw => hw.1.tendsto.comp hw.2)
    (by
      filter_upwards [hu, hδ, hX, hG] with w huw hδw hXw hGw
      exact (huw.tendsto.comp hXw).min (hδw.tendsto.comp hGw)) hB

private theorem gapLowerBeforeParticleLower_bound_limit (δ ε : ℝ) (T : Time)
    (hδ : ∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime T δ) (G w))
    (hε : ∀ᵐ w ∂μ, ContinuousAt (cappedDownwardHitTime T ε) (X w))
    {c : ℝ} (hB : ∀ᶠ n in atTop, μ.real {w | gapLowerBeforeParticleLower δ ε T (Gn n w) (Xn n w)} ≤ c) :
    μ.real {w | gapLowerBeforeParticleLower δ ε T (G w) (X w)} ≤ c :=
  real_measure_lt_le_of_ae_tendsto μ
    (fun n => (measurable_cappedDownwardHitTime T δ).comp_aemeasurable (hmGn n))
    (fun n => (measurable_cappedDownwardHitTime T ε).comp_aemeasurable (hmXn n))
    ((measurable_cappedDownwardHitTime T δ).comp_aemeasurable hmG)
    ((measurable_cappedDownwardHitTime T ε).comp_aemeasurable hmX)
    ((hδ.and hG).mono fun _ hw => hw.1.tendsto.comp hw.2)
    ((hε.and hX).mono fun _ hw => hw.1.tendsto.comp hw.2) hB

/-- Positivity conclusion of the particle step. The competitor gap is
already positive. The finite logarithmic bound is only needed eventually
at each fixed choice of levels and cap. -/
theorem ae_positive_of_lowerBeforeUpperAndGap_bounds
    (hGpos : ∀ᵐ w ∂μ, ∀ t, 0 < G w t) {x₀ g₀ : ℝ} (hx₀ : 0 < x₀) (hg₀ : 0 < g₀)
    (C : ℝ → ℝ → Time → ℝ)
    (hB : ∀ l u δ, 0 < l → l < x₀ → x₀ < u → 0 < δ → δ < g₀ → ∀ T,
      ∀ᶠ n in atTop, μ.real {w | lowerBeforeUpperAndGap l u δ T (Xn n w) (Gn n w)} ≤
        C u δ T / (Real.log u - Real.log l)) :
    ∀ᵐ w ∂μ, ∀ t, 0 < X w t := by
  have hT (T : Time) : ∀ᵐ w ∂μ, ∀ t < T, 0 < X w t := by
    obtain ⟨L,U,hLU,_,_,hL,hU,hXgood⟩ :=
      exists_good_cappedHitTime_sequences μ X hmX (fun _ : Unit => T)
    obtain ⟨D,_,hDpos,_,_,hD,_,hGgood⟩ :=
      exists_good_cappedHitTime_sequences μ G hmG (fun _ : Unit => T)
    let E (k j : ℕ) := {w | x₀ < U k → D j < g₀ →
      (∀ s ≤ T, X w s < U k) → (∀ s ≤ T, D j < G w s) → ∀ s < T, 0 < X w s}
    have hE (k j : ℕ) : ∀ᵐ w ∂μ, w ∈ E k j := by
      by_cases hUk : x₀ < U k
      swap
      · exact Eventually.of_forall (fun _ h => (hUk h).elim)
      by_cases hDj : D j < g₀
      swap
      · exact Eventually.of_forall (fun _ _ h => (hDj h).elim)
      apply ae_iff.mpr
      apply measure_eq_zero_of_eventually_small μ (B := fun m =>
        {w | lowerBeforeUpperAndGap (L m) (U k) (D j) T (X w) (G w)})
        (f := fun m => C (U k) (D j) T / (Real.log (U k) - Real.log (L m)))
      · refine Eventually.of_forall fun m w hw => ?_
        change ¬ (x₀ < U k → D j < g₀ → (∀ s ≤ T, X w s < U k) →
          (∀ s ≤ T, D j < G w s) → ∀ s < T, 0 < X w s) at hw
        push Not at hw
        obtain ⟨_,_,hu,hδ,s,hs,hx⟩ := hw
        have hh : cappedDownwardHitTime T (L m) (X w) ≤ s :=
          (cappedDownwardHitTime_le_iff T (L m) (X w) hs).mpr
            ⟨s, le_rfl, hx.trans (hLU m).1.le⟩
        change cappedDownwardHitTime T (L m) (X w) < min _ _
        rw [cappedUpwardHitTime_eq_cap T (U k) (X w) hu,
          cappedDownwardHitTime_eq_cap T (D j) (G w) hδ, min_self]
        exact hh.trans_lt hs
      · filter_upwards [(tendsto_order.mp hL).2 x₀ hx₀] with m hm
        exact lowerBeforeUpperAndGap_bound_limit μ Xn Gn X G hmXn hmGn hmX hmG hX hG
          (L m) (U k) (D j) T
          (hXgood.mono fun _ hw => (hw m ()).1)
          (hXgood.mono fun _ hw => (hw k ()).2)
          (hGgood.mono fun _ hw => (hw j ()).1)
          (hB (L m) (U k) (D j) (hLU m).1 hm hUk (hDpos j).1 hDj T)
      · exact tendsto_div_log_sub_zero _ _ hL (fun m => (hLU m).1)
    filter_upwards [hGpos, ae_all_iff.mpr fun k => ae_all_iff.mpr (hE k)] with w hGw hEw
    obtain ⟨k,hk,huk⟩ := exists_upper_level T (X w) x₀ hU
    obtain ⟨j,hj,hδj⟩ := exists_lower_level T (G w) hGw hg₀ hD
    exact hEw k j hk hj huk hδj
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hT (n : Time)] with w hw t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact hw n t hn

/-- Positivity conclusion of the gap step. The parent particle is
already positive, and the finite gap bound is available at sufficiently
small relative-gap levels. -/
theorem ae_positive_of_gapLowerBeforeParticleLower_bounds
    (hXpos : ∀ᵐ w ∂μ, ∀ t, 0 < X w t) {x₀ g₀ : ℝ} (hx₀ : 0 < x₀) (hg₀ : 0 < g₀)
    (C : ℝ → Time → ℝ)
    (hB : ∀ δ ε, 0 < δ → δ < 1 → δ < g₀ → 0 < ε → ε < x₀ → ∀ T,
      ∀ᶠ n in atTop, μ.real {w | gapLowerBeforeParticleLower δ ε T (Gn n w) (Xn n w)} ≤
        C ε T / |Real.log δ|) :
    ∀ᵐ w ∂μ, ∀ t, 0 < G w t := by
  have hT (T : Time) : ∀ᵐ w ∂μ, ∀ t < T, 0 < G w t := by
    obtain ⟨L,_,hLpos,_,_,hL,_,hXgood⟩ :=
      exists_good_cappedHitTime_sequences μ X hmX (fun _ : Unit => T)
    obtain ⟨D,_,hDpos,_,_,hD,_,hGgood⟩ :=
      exists_good_cappedHitTime_sequences μ G hmG (fun _ : Unit => T)
    let E (j : ℕ) := {w | L j < x₀ → (∀ s ≤ T, L j < X w s) → ∀ s < T, 0 < G w s}
    have hE (j : ℕ) : ∀ᵐ w ∂μ, w ∈ E j := by
      by_cases hj : L j < x₀
      swap
      · exact Eventually.of_forall (fun _ h => (hj h).elim)
      apply ae_iff.mpr
      apply measure_eq_zero_of_eventually_small μ (B := fun m =>
        {w | gapLowerBeforeParticleLower (D m) (L j) T (G w) (X w)})
        (f := fun m => C (L j) T / |Real.log (D m)|)
      · refine Eventually.of_forall fun m w hw => ?_
        change ¬ (L j < x₀ → (∀ s ≤ T, L j < X w s) → ∀ s < T, 0 < G w s) at hw
        push Not at hw
        obtain ⟨_,hx,s,hs,hg⟩ := hw
        have hh : cappedDownwardHitTime T (D m) (G w) ≤ s :=
          (cappedDownwardHitTime_le_iff T (D m) (G w) hs).mpr
            ⟨s, le_rfl, hg.trans (hDpos m).1.le⟩
        change cappedDownwardHitTime T (D m) (G w) < cappedDownwardHitTime T (L j) (X w)
        rw [cappedDownwardHitTime_eq_cap T (L j) (X w) hx]
        exact hh.trans_lt hs
      · filter_upwards [(tendsto_order.mp hD).2 g₀ hg₀] with m hm
        exact gapLowerBeforeParticleLower_bound_limit μ Xn Gn X G hmXn hmGn hmX hmG hX hG
          (D m) (L j) T (hGgood.mono fun _ hw => (hw m ()).1)
          (hXgood.mono fun _ hw => (hw j ()).1)
          (hB (D m) (L j) (hDpos m).1 (hDpos m).2.1 hm (hLpos j).1 hj T)
      · exact tendsto_div_abs_log_zero _ hD (fun m => (hDpos m).1)
    filter_upwards [hXpos, ae_all_iff.mpr hE] with w hXw hEw
    obtain ⟨j,hj,hεj⟩ := exists_lower_level T (X w) hXw hx₀ hL
    exact hEw j hj hεj
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hT (n : Time)] with w hw t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact hw n t hn

end Probability

end ISDE
