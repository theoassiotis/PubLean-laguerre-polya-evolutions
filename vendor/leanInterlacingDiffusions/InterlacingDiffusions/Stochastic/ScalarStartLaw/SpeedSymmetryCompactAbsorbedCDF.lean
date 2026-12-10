module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactConservativeMeasure
public import InterlacingDiffusions.Stochastic.ScalarKilledTransitionDensity

/-! The full compact absorbed path can have atoms at its physical
endpoints. Its actual time and resolvent CDFs are continuous at interior
thresholds in the arguments needed for compact Siegmund duality. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- A finite real measure has a continuous upper-tail function at each
threshold without an atom. -/
theorem measureReal_Ici_continuousAt_of_singleton_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℝ} (hz : μ {z} = 0) :
    ContinuousAt (fun x : ℝ => μ.real (Ici x)) z := by
  let Y (x w : ℝ) := w - x
  have hY (x : ℝ) : Measurable (Y x) := measurable_id.sub measurable_const
  have he (x : ℝ) : (Measure.map (Y x) μ).real (Ici (0 : ℝ)) = μ.real (Ici x) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (hY x) measurableSet_Ici]
    congr 2
    ext w
    change 0 ≤ w - x ↔ x ≤ w
    exact sub_nonneg
  simp_rw [← he]
  apply measureReal_map_continuousAt_of_frontier_null
    (P := μ) (A := Ici (0 : ℝ)) measurableSet_Ici
    (fun x => (hY x).aemeasurable)
    (Eventually.of_forall fun w => (continuous_const.sub continuous_id).continuousAt)
  apply measure_mono_null (frontier_Ici_subset (0 : ℝ))
  rw [Measure.map_apply (hY z) (measurableSet_singleton _)]
  have hs : Y z ⁻¹' {(0 : ℝ)} = {z} := by
    ext w
    change w - z = 0 ↔ w = z
    exact sub_eq_zero
  rwa [hs]

namespace ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

theorem finite_exit_endpoint {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, F.exitTime ω = (s : WithTop ℝ≥0) →
      F.path s ω = l ∨ F.path s ω = u := by
  filter_upwards [F.finite_exit_eventually_clock R hlx hxu hI,
    F.path_original_prefix R hlx hxu hI] with ω hclock hp s hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hclock s hs)
  obtain ⟨n, hn⟩ := scalarInteriorHorizon_covers s
  let m := max N n
  have hm := hN m (le_max_left _ _)
  have hlt : s < scalarInteriorHorizon m := hn.trans_le
    (scalarInteriorHorizon_monotone (le_max_right _ _))
  have ht : scalarInteriorExit (F.prefix_data m).path l u (scalarInteriorHorizon m) ω <
      scalarInteriorHorizon m := by
    change F.clock m ω < _
    rwa [hm]
  have he := (F.prefix_data m).exit_endpoint_of_lt_cap (scalarInteriorHorizon_pos m) hlx hxu ω ht
  change (F.prefix_data m).path (F.clock m ω) ω = l ∨
    (F.prefix_data m).path (F.clock m ω) ω = u at he
  rw [hp m _ le_rfl, hm] at he
  exact he

theorem absorbedLaw_singleton_interior {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) {z : ℝ} (hz : z ∈ Ioo l u) :
    Measure.map (F.path t) P {z} = 0 := by
  have hm := ((F.path_adapted t).mono (ℱ.le t)).measurable
  calc
    _ = P (F.path t ⁻¹' {z}) :=
      Measure.map_apply hm (measurableSet_singleton _)
    _ = P ((F.path t ⁻¹' {z}) ∩ {ω | (t : WithTop ℝ≥0) < F.exitTime ω}) := by
      apply measure_congr
      filter_upwards [F.finite_exit_endpoint R hlx hxu hI,
        F.path_freezes_at_exit R hlx hxu hI] with ω hEnd hFreeze
      apply propext
      constructor
      · intro h₁
        refine ⟨h₁, ?_⟩
        by_contra h₂
        have hle : F.exitTime ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt h₂
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (hle.trans_lt (WithTop.coe_lt_top _)).ne
        have hts : s ≤ t := WithTop.coe_le_coe.mp (hs.le.trans hle)
        have h := hFreeze s hs.symm t hts
        have h₁' : F.path t ω = z := h₁
        rcases hEnd s hs.symm with hl | hu
        · exact hz.1.ne (hl.symm.trans (h.symm.trans h₁'))
        · exact hz.2.ne (h₁'.symm.trans (h.trans hu))
      · exact fun h => h.1
    _ = F.killedLaw t {z} := by
      rw [killedLaw, Measure.map_apply hm (measurableSet_singleton _),
        Measure.restrict_apply (hm (measurableSet_singleton _))]
    _ = 0 := by
      obtain ⟨n, hn⟩ := scalarInteriorHorizon_covers t
      rw [F.killedLaw_eq_prefix_of_lt R hlx hxu hI n t hn]
      exact DriftTilt.compactKilledLaw_absolutelyContinuous_of_regular (F.prefix_data n) (F.noise_cap n)
        (F.noise_bound n) (scalarInteriorHorizon_pos n) hlx hxu R hI ht (measure_singleton z)

theorem absorbedResolventLaw_singleton_interior {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I) {rate : ℝ} (hRate : 0 < rate)
    {z : ℝ} (hz : z ∈ Ioo l u) :
    (F.absorbedResolventLaw R hlx hxu hI hRate).law {z} = 0 := by
  let D := F.absorbedResolventLaw R hlx hxu hI hRate
  let : IsFiniteMeasure D.law := D.finite
  have h := D.laplace {z} (measurableSet_singleton _)
  have hzero : D.law.real {z} = 0 := by
    rw [h]
    refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioi (0 : ℝ))) ℝ ℝ)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [measureReal_def, F.absorbedLaw_singleton_interior R hlx hxu hI (Real.toNNReal_pos.mpr ht) hz,
      ENNReal.toReal_zero, mul_zero]
  rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with h0 | hinf
  · exact h0
  · exact (measure_ne_top D.law _ hinf).elim

/-- Positive-time CDF continuity of the actual compact absorbed path in
observation time at an interior threshold. -/
theorem absorbedLaw_Ici_continuousAt {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)
    {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : z ∈ Ioo l u) :
    ContinuousAt (fun s : ℝ => (Measure.map (F.path s.toNNReal) P).real (Ici z)) t := by
  have hM (s : ℝ) : AEMeasurable (F.path s.toNNReal) P :=
    ((F.path_adapted s.toNNReal).mono (ℱ.le s.toNNReal)).measurable.aemeasurable
  have hC : ∀ᵐ ω ∂P, ContinuousAt (fun s : ℝ => F.path s.toNNReal ω) t :=
    (F.path_continuous R hlx hxu hI).mono
      (fun _ h => (h.comp continuous_real_toNNReal).continuousAt)
  exact measureReal_map_continuousAt_of_frontier_null measurableSet_Ici hM hC
    (measure_mono_null (frontier_Ici_subset _)
      (F.absorbedLaw_singleton_interior R hlx hxu hI (Real.toNNReal_pos.mpr ht) hz))

end ScalarCompactHorizonFamily
end InterlacingDiffusions.Stochastic
