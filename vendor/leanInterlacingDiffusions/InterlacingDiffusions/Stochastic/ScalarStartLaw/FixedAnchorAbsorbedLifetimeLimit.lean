module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw

/-! Actual conservative compact observations converge to the lifetime path
continued at its extended-real endpoint trace. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Read the capped compact path at the observation time, or at its actual
capped exit if that occurs first. -/
def compactAbsorbedObservation (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (F.prefix_data n).path (min (F.clock n ω) t) ω

theorem compactAbsorbedObservation_measurable (n : ℕ) (t : ℝ≥0) :
    Measurable (F.compactAbsorbedObservation n t) := by
  have hm := ((F.prefix_data n).adapted.stoppedProcess (F.prefix_data n).continuous_path
    (F.clock_isStoppingTime n)) t
  convert ((hm.mono (ℱ.le t)).measurable) using 1
  funext ω
  change (F.prefix_data n).path (min (F.clock n ω) t) ω =
    (F.prefix_data n).path (WithTop.untopA (min (t : WithTop ℝ≥0) (F.clock n ω))) ω
  rw [← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe,min_comm]

theorem compactAbsorbedObservation_tendsto
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (F.compactAbsorbedObservation n t ω : EReal))
      atTop (𝓝 (F.absorbedPath t ω)) := by
  filter_upwards [F.consistency_event,F.path_prefix,F.clock_tendsto_finite_lifetime,
    F.finite_lifetime_tendsto_endpoint hnull R] with ω hCons hPrefix hClocks hTrace
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · obtain ⟨N,hN⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
    rw [absorbedPath,ite_eq_left ht]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn => ?_⟩)
    have hnt : t ≤ F.clock n ω := hN.le.trans (hCons N n hn).1
    change (F.path t ω : EReal) = ((F.prefix_data n).path (min (F.clock n ω) t) ω : EReal)
    rw [min_eq_right hnt,← hPrefix n t hnt]
  · have hτ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht)
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hτ
    rw [absorbedPath,ite_eq_right ht]
    refine ((hTrace L hL.symm).comp (hClocks L hL.symm)).congr' (Eventually.of_forall fun n => ?_)
    have hn : F.clock n ω ≤ t := WithTop.coe_le_coe.mp
      ((le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) n).trans (le_of_not_gt ht))
    change (F.path (F.clock n ω) ω : EReal) =
      ((F.prefix_data n).path (min (F.clock n ω) t) ω : EReal)
    rw [min_eq_left hn,← hPrefix n _ le_rfl]

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem cdfMeasureReal_tendsto_of_ae_eventually
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {D : ℕ → Set Ω} {A : Set Ω} (hD : ∀ n, MeasurableSet (D n)) (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (ω ∈ D n ↔ ω ∈ A)) :
    Tendsto (fun n => P.real (D n)) atTop (𝓝 (P.real A)) := by
  simp_rw [← integral_indicator_one (hD _)]
  rw [← integral_indicator_one hA]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact fun n => (measurable_const.indicator (hD n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ D n <;> simp [hω, indicator_of_mem, indicator_of_notMem]
  · filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw,indicator_of_mem (hn.mpr hw)]
    · rw [indicator_of_notMem hw,indicator_of_notMem (fun hd => hw (hn.mp hd))]

/-- CDF convergence at a threshold outside the atoms of the actual limit
law, with the weak inequality used in both the compact and limit CDF. -/
theorem cdfMeasureReal_tendsto_of_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → EReal} {X : Ω → EReal} (hY : ∀ n, Measurable (Y n)) (hX : Measurable X)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    (v : EReal) (hv : Measure.map X P {v} = 0) :
    Tendsto (fun n => (Measure.map (Y n) P).real (Iic v)) atTop (𝓝 ((Measure.map X P).real (Iic v))) := by
  simp only [Measure.real, Measure.map_apply (hY _) measurableSet_Iic,
    Measure.map_apply hX measurableSet_Iic]
  change Tendsto (fun n => P.real (Y n ⁻¹' Iic v)) atTop (𝓝 (P.real (X ⁻¹' Iic v)))
  rw [Measure.map_apply hX (measurableSet_singleton _)] at hv
  have hne : ∀ᵐ ω ∂P, X ω ≠ v := by
    rw [ae_iff]
    simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using hv
  apply cdfMeasureReal_tendsto_of_ae_eventually (fun n => hY n measurableSet_Iic)
    (hX measurableSet_Iic)
  filter_upwards [h,hne] with ω hω hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · filter_upwards [hω.eventually (gt_mem_nhds hlt)] with n hn
    exact iff_of_true (le_of_lt hn) hlt.le
  · filter_upwards [hω.eventually (lt_mem_nhds hgt)] with n hn
    exact iff_of_false (not_le_of_gt hn) (not_le_of_gt hgt)

/-- Right continuity along any sequence of thresholds approaching from
above, valid at atoms including infinite endpoints. -/
theorem cdfMeasureReal_tendsto_of_thresholds_above (μ : Measure EReal) [IsFiniteMeasure μ]
    {v : EReal} {w : ℕ → EReal} (hle : ∀ n, v ≤ w n)
    (h : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => μ.real (Iic (w n))) atTop (𝓝 (μ.real (Iic v))) := by
  apply cdfMeasureReal_tendsto_of_ae_eventually (fun n => measurableSet_Iic) measurableSet_Iic
  refine Eventually.of_forall fun z => ?_
  by_cases hle' : z ≤ v
  · exact Eventually.of_forall fun n => iff_of_true (hle'.trans (hle n)) hle'
  · filter_upwards [h.eventually (gt_mem_nhds (lt_of_not_ge hle'))] with n hn
    exact iff_of_false (not_le_of_gt hn) hle'

end InterlacingDiffusions.Stochastic.ScalarStartLaw
