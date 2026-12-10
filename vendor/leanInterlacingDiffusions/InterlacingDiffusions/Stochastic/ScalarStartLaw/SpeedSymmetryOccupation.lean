module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitResolvent
public import InterlacingDiffusions.Analysis.CompactDirichletResolvent
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Uncapped killed marginals of the actual common compact stopped process,
and symmetry of its discounted occupation in the common speed weight. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The uncapped scalar marginal subsequently killed at the true compact exit. -/
def killedLaw (t : ℝ≥0) : Measure ℝ :=
  Measure.map (F.path t) (P.restrict {ω | (t : WithTop ℝ≥0) < F.exitTime ω})

theorem survival_measurableSet (t : ℝ≥0) :
    MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < F.exitTime ω} := by
  simpa only [compl_ofPred, not_le] using (F.exitTime_isStoppingTime t).compl

theorem killedLaw_mass (t : ℝ≥0) :
    F.killedLaw t univ = P {ω | (t : WithTop ℝ≥0) < F.exitTime ω} := by
  rw [killedLaw, Measure.map_apply ((F.path_adapted t).mono (ℱ.le t)).measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]

theorem killedLaw_mass_le_one (t : ℝ≥0) : F.killedLaw t univ ≤ 1 := by
  rw [F.killedLaw_mass t]
  exact prob_le_one

variable {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)

include R hlx hxu hI in
theorem prefix_killedLaw_eq_common (n : ℕ) (t : ℝ≥0) :
    (F.prefix_data n).killedLaw t =
      Measure.map (F.path t) (P.restrict {ω | t < F.clock n ω}) := by
  apply Measure.map_congr
  have hs : MeasurableSet {ω | t < F.clock n ω} := by
    apply ℱ.le t
    simpa only [WithTop.coe_le_coe, compl_ofPred, not_le] using (F.clock_isStoppingTime n t).compl
  apply (ae_restrict_iff' hs).mpr
  filter_upwards [F.path_original_prefix R hlx hxu hI] with ω he ht
  exact he n t ht.le

include R hlx hxu hI in
theorem prefix_killedLaw_monotone (t : ℝ≥0) :
    Monotone (fun n => (F.prefix_data n).killedLaw t) := by
  intro n m hnm
  dsimp only
  rw [F.prefix_killedLaw_eq_common R hlx hxu hI n t,
    F.prefix_killedLaw_eq_common R hlx hxu hI m t]
  apply Measure.map_mono
  · apply Measure.restrict_mono_ae
    filter_upwards [F.clock_monotone R hlx hxu hI] with ω hm ht
    exact ht.trans_le (hm hnm)
  · exact ((F.path_adapted t).mono (ℱ.le t)).measurable

include R hlx hxu hI in
theorem killedLaw_apply_eq_iSup (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    F.killedLaw t A = ⨆ n, (F.prefix_data n).killedLaw t A := by
  let s : ℕ → Set Ω := fun n => (F.path t ⁻¹' A) ∩ {ω | t < F.clock n ω}
  have hp : Measurable (F.path t) := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have he : (F.path t ⁻¹' A) ∩ {ω | (t : WithTop ℝ≥0) < F.exitTime ω} = ⋃ n, s n := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, s]
    change _ ∧ (t : WithTop ℝ≥0) < ⨆ n, (F.clock n ω : WithTop ℝ≥0) ↔ _
    simp only [lt_iSup_iff, WithTop.coe_lt_coe]
    exact ⟨fun ⟨ha, n, hn⟩ => ⟨n, ha, hn⟩, fun ⟨n, ha, hn⟩ => ⟨ha, n, hn⟩⟩
  rw [killedLaw, Measure.map_apply hp hA, Measure.restrict_apply (hp hA), he,
    measure_iUnion_eq_iSup_accumulate]
  apply iSup_congr
  intro n
  rw [F.prefix_killedLaw_eq_common R hlx hxu hI n t, Measure.map_apply hp hA,
    Measure.restrict_apply (hp hA)]
  apply measure_congr
  filter_upwards [F.clock_monotone R hlx hxu hI] with ω hm
  simp only [mem_accumulate, s, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact propext ⟨fun ⟨m, hmn, ha, ht⟩ => ⟨ha, ht.trans_le (hm hmn)⟩,
    fun ⟨ha, ht⟩ => ⟨n, le_rfl, ha, ht⟩⟩

include R hlx hxu hI in
/-- A physical compact law agrees exactly with any finite-horizon construction
whose deterministic cap is strictly later than the observation time. -/
theorem killedLaw_eq_prefix_of_lt (n : ℕ) (t : ℝ≥0) (ht : t < scalarInteriorHorizon n) :
    F.killedLaw t = (F.prefix_data n).killedLaw t := by
  rw [killedLaw, F.prefix_killedLaw_eq_common R hlx hxu hI n t]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [F.before_exit_positive R hlx hxu hI, F.clock_eq_common_path_exit R hlx hxu hI,
    F.path_continuous R hlx hxu hI] with ω hpos hclock hcont
  change ({ω | (t : WithTop ℝ≥0) < F.exitTime ω} : Set Ω) ω =
    ({ω | t < F.clock n ω} : Set Ω) ω
  refine propext ⟨?_, fun h => (WithTop.coe_lt_coe.mpr h).trans_le
    (le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n)⟩
  intro h
  by_contra hnt
  have hle : F.clock n ω ≤ t := le_of_not_gt hnt
  have hh := boundedClosedExitTime_touch (scalarInteriorSensor F.path l u)
    (scalarInteriorHorizon n) ω (scalarInteriorSensor_continuous _ l u ω hcont)
    (by change scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω < _
        rw [← hclock n]
        exact hle.trans_lt ht)
  change scalarInteriorSensor F.path l u (scalarInteriorExit F.path l u
    (scalarInteriorHorizon n) ω) ω ≤ 0 at hh
  rw [← hclock n] at hh
  exact hh.not_gt (hpos (F.clock n ω) ((WithTop.coe_le_coe.mpr hle).trans_lt h))

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
