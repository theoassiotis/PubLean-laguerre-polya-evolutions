module

public import GLNSpde.Entire.PositivePathLimit
public import GLNSpde.Finite.CompactContainment
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The enhanced trace tail bound passed from the finite laws through
Proposition 2.4. The finite estimate is uniform in rank. -/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal Topology NNReal

namespace GLNSpde

open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

/-- A normalized finite trace tail at a fixed time, obtained from the
maximal estimate for the discounted trace. -/
theorem finiteGL_trace_tail_at_time (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (t : Time) {a : ℝ} (ha : 0 < a) :
    (Real.exp (-(θ / 2) * (t : ℝ)) * a) * (μ : Measure (Path (WPlus n))).real
      {p | a < ∑ i, scaledRow (p t).1 i} ≤ ∑ i, scaledRow x.1 i := by
  let b := Real.exp (-(θ / 2) * (t : ℝ)) * a
  have hb : 0 < b := mul_pos (Real.exp_pos _) ha
  apply le_trans _ (finiteGL_discountedTrace_maximal θ μ x hstart hSDE t hb)
  apply mul_le_mul_of_nonneg_left _ hb.le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro p hp
  have hlt : b < glDiscountedTrace θ p t := mul_lt_mul_of_pos_left hp (Real.exp_pos _)
  change b ≤ prefixNorm t (glDiscountedTrace θ p)
  by_contra! h
  exact (not_lt_of_ge (hlt.trans_le (Real.le_norm_self _)).le) ((prefixNorm_lt_iff.mp h) t le_rfl)

/-- From the finite weak laws and Proposition 2.4, the enhanced mass has an
explicit tail at every time. This estimate requires no moment of an
infinite-dimensional stochastic integral. -/
theorem glEnhancedTrace_tail (θ : ℝ) {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X)
    (v : UpsilonPlus) (t : Time) {a : ℝ} (ha : 0 < a) :
    ((X v : Measure (Path UpsilonPlus)) {p | a < (p t).val.2}) ≤
      ENNReal.ofReal (v.val.2 / (Real.exp (-(θ / 2) * (t : ℝ)) * a)) := by
  let b := Real.exp (-(θ / 2) * (t : ℝ)) * a
  have hb : 0 < b := mul_pos (Real.exp_pos _) ha
  let A : Set (Path UpsilonPlus) := {p | a < (p t).val.2}
  have hA : IsOpen A :=
    isOpen_lt continuous_const ((continuous_snd.comp continuous_subtype_val).comp (continuous_eval_const t))
  let x := positiveApproximation v
  obtain ⟨ν, hν, hlim⟩ := hX v x (tendsto_positiveApproximation v)
  have hbound (n : ℕ) : (ν n : Measure (Path UpsilonPlus)) A ≤ ENNReal.ofReal (v.val.2 / b) := by
    let μ := finite n (x n)
    obtain ⟨hs, hS⟩ := (hfinite n (x n) μ).mpr rfl
    obtain ⟨F, hF, hGraph, hmap⟩ := hν n
    have hm : (ν n : Measure (Path UpsilonPlus)) A =
        (μ : Measure (Path (WPlus (n + 1)))) {p | a < ∑ i, scaledRow (p t).1 i} := by
      rw [← hmap, Measure.map_apply hF hA.measurableSet]
      apply measure_congr
      filter_upwards [hGraph] with p hp
      change (a < (F p t).val.2) = (a < ∑ i, scaledRow (p t).1 i)
      rw [hp t]
      rfl
    have h := finiteGL_trace_tail_at_time θ μ (x n) hs hS t ha
    change b * (μ : Measure (Path (WPlus (n + 1)))).real
      {p | a < ∑ i, scaledRow (p t).1 i} ≤ _ at h
    rw [sum_scaled_positiveApproximation] at h
    have hr : (μ : Measure (Path (WPlus (n + 1)))).real
        {p | a < ∑ i, scaledRow (p t).1 i} ≤ v.val.2 / b := (le_div_iff₀ hb).mpr
      (by rw [mul_comm]; exact h)
    rw [hm]
    have he := ENNReal.ofReal_le_ofReal hr
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hA).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently)

/-- The enhanced configuration of mass zero. -/
def positiveZeroState : UpsilonPlus :=
  ⟨(fun _ => 0, 0), ⟨⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩, by simp, by simp⟩⟩

private theorem eq_positiveZeroState_of_mass_zero {v : UpsilonPlus} (hv : v.val.2 = 0) :
    v = positiveZeroState := by
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) hv
  have h := positiveState_coordinate_le v i
  rw [hv, zero_div] at h
  exact h.antisymm (v.2.1.2 i)

private theorem positiveMass_separates_closed {F : Set UpsilonPlus}
    (hF : IsClosed F) (hz : positiveZeroState ∉ F) :
    ∃ a > (0 : ℝ), ∀ v ∈ F, a < v.val.2 := by
  let C := (fun v : UpsilonPlus => v.val.2) '' ({v | v.val.2 ≤ 1} ∩ F)
  have hC : IsCompact C := ((isCompact_positiveMassSublevel 1).inter_right hF).image
    (continuous_snd.comp continuous_subtype_val)
  have h0 : (0 : ℝ) ∈ Cᶜ := by
    rintro ⟨v, hv, he⟩
    exact hz ((eq_positiveZeroState_of_mass_zero he) ▸ hv.2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl 0 h0
  let a := min (r / 2) (1 / 2)
  refine ⟨a, lt_min (by positivity) (by positivity), ?_⟩
  intro v hv
  by_contra! h
  have hmass : 0 ≤ v.val.2 := (tsum_nonneg v.2.1.2).trans v.2.2.2
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have ha₂ : a < r := (min_le_left _ _).trans_lt (by linarith)
  have hmem : v.val.2 ∈ C := ⟨v, ⟨h.trans ha₁, hv⟩, rfl⟩
  apply hball _ hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hmass]
  exact h.trans_lt ha₂

private theorem tendsto_glTraceTailBound (θ : ℝ) (hθ : θ < 0) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : Time => ENNReal.ofReal (c / (Real.exp (-(θ / 2) * (t : ℝ)) * a)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hE := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by linarith : θ / 2 < 0))
  have hb : Tendsto (fun t : Time => c / a * Real.exp ((θ / 2) * (t : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using hE.const_mul (c / a)
  convert ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb using 1
  · funext t
    congr 1
    rw [neg_mul, Real.exp_neg]
    field_simp [ha.ne', Real.exp_ne_zero]
  · rw [ENNReal.ofReal_zero]

/-- The deterministic law of the zero enhanced state. -/
noncomputable def positiveZeroLaw : ProbabilityMeasure UpsilonPlus :=
  ⟨Measure.dirac positiveZeroState, inferInstance⟩

/-- Conditional on the finite laws and the enhanced path limit, the
enhanced states converge in law to mass zero when `θ < 0`. -/
theorem glEnhancedLaw_tendsto_zero (θ : ℝ) (hθ : θ < 0)
    {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X) (v : UpsilonPlus) :
    Tendsto (fun t => evaluationLaw (X v) t) atTop (𝓝 positiveZeroLaw) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  by_cases hz : positiveZeroState ∈ F
  · change _ ≤ Measure.dirac positiveZeroState F
    rw [Measure.dirac_apply_of_mem hz]
    calc
      _ ≤ limsup (fun _ : Time => (1 : ℝ≥0∞)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun _ => prob_le_one)
      _ = _ := limsup_const _
  · obtain ⟨a, ha, hsep⟩ := positiveMass_separates_closed hF hz
    have hb (t : Time) : (evaluationLaw (X v) t : Measure UpsilonPlus) F ≤
        ENNReal.ofReal (v.val.2 / (Real.exp (-(θ / 2) * (t : ℝ)) * a)) := by
      rw [evaluationLaw, ProbabilityMeasure.map_apply' _ (ContinuousMap.measurable_eval t).aemeasurable
        hF.measurableSet]
      exact (measure_mono (fun p hp => hsep (p t) hp)).trans
        (glEnhancedTrace_tail θ hfinite hX v t ha)
    have hdir : (positiveZeroLaw : Measure UpsilonPlus) F = 0 := by
      change Measure.dirac positiveZeroState F = 0
      rw [Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_notMem hz]
    rw [hdir]
    exact (limsup_le_limsup (Eventually.of_forall hb)).trans_eq
      (tendsto_glTraceTailBound θ hθ v.val.2 ha).limsup_eq

private theorem evaluationLaw_positiveCanonicalPathLaw (μ : PathLaw UpsilonPlus) (t : Time) :
    evaluationLaw (positiveCanonicalPathLaw μ) t =
      (evaluationLaw μ t).map positiveCanonicalHomeomorph := by
  apply Subtype.ext
  change ((μ : Measure (Path UpsilonPlus)).map positiveCanonicalPathHomeomorph).map
      (fun p => p t) = ((μ : Measure (Path UpsilonPlus)).map (fun p => p t)).map positiveCanonicalHomeomorph
  rw [Measure.map_map (ContinuousMap.measurable_eval t) positiveCanonicalPathHomeomorph.continuous.measurable,
    Measure.map_map positiveCanonicalHomeomorph.continuous.measurable (ContinuousMap.measurable_eval t)]
  rfl

/-- The long-time entire-function conclusion of Theorem 1.4, conditional
on its finite weak laws and enhanced path convergence. -/
theorem glEntireLaw_tendsto_constantOne (θ : ℝ) (hθ : θ < 0)
    {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X) :
    ∃ μ : ProbabilityMeasure LPPlus, isConstantOneLaw μ ∧
      ∀ v, Tendsto (evaluationLaw (positiveCanonicalPathLaw (X v))) atTop (𝓝 μ) := by
  refine ⟨positiveZeroLaw.map positiveCanonicalHomeomorph, ?_, ?_⟩
  · unfold isConstantOneLaw
    change ∀ᵐ f ∂(Measure.dirac positiveZeroState).map positiveCanonicalHomeomorph, ∀ z, f.1.1 z = 1
    rw [Measure.map_dirac' positiveCanonicalHomeomorph.continuous.measurable]
    filter_upwards [ae_eq_dirac (a := positiveCanonicalHomeomorph positiveZeroState) (fun f : LPPlus => f)]
      with f hf
    intro z
    change f = positiveCanonicalHomeomorph positiveZeroState at hf
    rw [hf, positiveCanonicalHomeomorph_apply]
    simp [positiveProduct, positiveZeroState]
  · intro v
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (glEnhancedLaw_tendsto_zero θ hθ hfinite hX v) positiveCanonicalHomeomorph.continuous
    exact ht.congr' (Eventually.of_forall fun t => (evaluationLaw_positiveCanonicalPathLaw (X v) t).symm)

end GLNSpde
