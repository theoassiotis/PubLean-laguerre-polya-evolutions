module

public import InterlacingDiffusions.Analysis.ScalarDiffusionEndpoint

/-! Actual absorption at the extended-real trace of the open-interval
diffusion. The trace is frozen from its true interior lifetime onwards. -/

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

/-- Continue the actual path by its extended-real endpoint value from the
true lifetime onwards. At infinite lifetime only the interior clause is used. -/
def absorbedPath (t : ℝ≥0) (ω : Ω) : EReal :=
  if (t : WithTop ℝ≥0) < F.lifetime ω then (F.path t ω : EReal) else F.endpoint ω

theorem absorbedPath_jointlyMeasurable : Measurable (uncurry F.absorbedPath) :=
  Measurable.ite
    (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst)
      (F.lifetime_isStoppingTime.measurable'.comp measurable_snd))
    (continuous_coe_real_ereal.measurable.comp F.path_joint_measurable)
    (F.endpoint_measurable.comp measurable_snd)

theorem absorbedPath_adapted : Adapted ℱ F.absorbedPath := by
  intro t
  let Y (n : ℕ) : Ω → EReal := fun ω =>
    ((stoppedProcess (F.prefix_data n).path (fun η => (F.clock n η : WithTop ℝ≥0)) t ω : ℝ) : EReal)
  have hY (n : ℕ) : Measurable[ℱ t] (Y n) :=
    continuous_coe_real_ereal.measurable.comp
      (((F.prefix_data n).adapted.stoppedProcess (F.prefix_data n).continuous_path
        (F.clock_isStoppingTime n)) t).measurable
  have hEq : F.absorbedPath t = fun ω =>
      if (t : WithTop ℝ≥0) < F.lifetime ω then (F.path t ω : EReal) else
        limsup (fun n => Y n ω) atTop := by
    funext ω
    by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
    · change (if (t : WithTop ℝ≥0) < F.lifetime ω then (F.path t ω : EReal) else F.endpoint ω) = _
      rw [ite_eq_left ht, ite_eq_left ht]
    · simp only [absorbedPath, ite_eq_right ht, endpoint]
      congr 1
      funext n
      have hc : (F.clock n ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
        (le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) n).trans (le_of_not_gt ht)
      simp only [Y, stoppedProcess, min_eq_right hc, WithTop.untopA, WithTop.untopD_coe]
  rw [hEq]
  refine Measurable.ite ?_ (continuous_coe_real_ereal.measurable.comp (F.path_adapted t).measurable)
    (Measurable.limsup hY)
  simpa only [compl_ofPred,not_le] using (F.lifetime_isStoppingTime t).compl

/-- The continuation is almost surely continuous, including at a finite
actual lifetime. The endpoint value is the previously proved left trace. -/
theorem absorbedPath_continuous_ae
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, Continuous (fun t => F.absorbedPath t ω) := by
  filter_upwards [F.path_continuousAt_before_lifetime,F.finite_lifetime_tendsto_endpoint hnull R]
    with ω hC hTrace
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy (t : WithTop ℝ≥0) (F.lifetime ω) with h | h | h
  · apply (continuous_coe_real_ereal.continuousAt.comp (hC t h)).congr_of_eventuallyEq
    have ho : IsOpen {s : ℝ≥0 | (s : WithTop ℝ≥0) < F.lifetime ω} :=
      isOpen_lt WithTop.continuous_coe continuous_const
    filter_upwards [ho.mem_nhds h] with s hs
    exact ite_eq_left hs
  · have hE : F.absorbedPath t ω = F.endpoint ω := ite_eq_right (not_lt.mpr h.symm.le)
    rw [← continuousWithinAt_univ, ← Iio_union_Ici (a := t), continuousWithinAt_union]
    constructor
    · change Tendsto (fun s => F.absorbedPath s ω) (𝓝[<] t) (𝓝 (F.absorbedPath t ω))
      rw [hE]
      apply (hTrace t h.symm).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left (h ▸ WithTop.coe_lt_coe.mpr hs)).symm
    · change Tendsto (fun s => F.absorbedPath s ω) (𝓝[≥] t) (𝓝 (F.absorbedPath t ω))
      rw [hE]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (not_lt.mpr (h.symm.le.trans (WithTop.coe_le_coe.mpr hs)))).symm
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => F.endpoint ω) t).congr_of_eventuallyEq
    have ho : IsOpen {s : ℝ≥0 | F.lifetime ω < (s : WithTop ℝ≥0)} :=
      isOpen_lt continuous_const WithTop.continuous_coe
    filter_upwards [ho.mem_nhds h] with s hs
    exact ite_eq_right (not_lt.mpr hs.le)

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
