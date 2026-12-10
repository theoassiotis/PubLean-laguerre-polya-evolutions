module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestart

/-! The stopped filtration of a finite clock and the actual Brownian
driver for a restarted stochastic equation. -/

@[expose] public section
noncomputable section

open Set MeasureTheory MeasurableSpace ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- A nonnegative deterministic wait after an actual finite stopping clock
is again a stopping clock. -/
theorem isStoppingTime_nnreal_add_const
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => ((r ω + t : ℝ≥0) : WithTop ℝ≥0)) := by
  intro j
  by_cases ht : t ≤ j
  · have hEvent : {ω : Ω | (↑(r ω + t) : WithTop ℝ≥0) ≤ ↑j} =
        {ω : Ω | (↑(r ω) : WithTop ℝ≥0) ≤ ↑(j - t)} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      constructor
      · intro h
        have h' : r ω + t ≤ (j - t) + t := by rwa [tsub_add_cancel_of_le ht]
        exact (add_le_add_iff_right t).mp h'
      · intro h
        calc
          r ω + t ≤ (j - t) + t := add_le_add_left h t
          _ = j := tsub_add_cancel_of_le ht
    rw [hEvent]
    exact ℱ.mono tsub_le_self _ (hr.measurableSet_le (j - t))
  · have hEvent : {ω : Ω | (↑(r ω + t) : WithTop ℝ≥0) ≤ ↑j} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_empty_iff_false, iff_false]
      intro h
      exact ht ((by simp : t ≤ r ω + t).trans h)
    rw [hEvent]
    exact @MeasurableSet.empty Ω (ℱ j)

/-- The filtration observed at the original stopping clock plus elapsed
time. At elapsed time `t` this is the actual stopped sigma algebra at
`r+t`. -/
def stoppedShiftFiltration {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 m)
    (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Filtration ℝ≥0 m where
  seq t := (isStoppingTime_nnreal_add_const hr t).measurableSpace
  mono' _ _ hst := (isStoppingTime_nnreal_add_const hr _).measurableSpace_mono
    (isStoppingTime_nnreal_add_const hr _)
    (fun ω => WithTop.coe_le_coe.mpr (add_le_add_right hst (r ω)))
  le' t := (isStoppingTime_nnreal_add_const hr t).measurableSpace_le

/-- The initial sigma algebra for the shifted filtration is the original
sigma algebra stopped at the restart clock. -/
@[simp] theorem stoppedShiftFiltration_zero
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    stoppedShiftFiltration ℱ r hr 0 = hr.measurableSpace := by
  apply le_antisymm
  · exact (isStoppingTime_nnreal_add_const hr 0).measurableSpace_mono hr
      (fun ω => WithTop.coe_le_coe.mpr (by rw [add_zero]))
  · exact hr.measurableSpace_mono (isStoppingTime_nnreal_add_const hr 0)
      (fun ω => WithTop.coe_le_coe.mpr (by rw [add_zero]))

/-- Initial information on the original filtration is present at every
elapsed time of the shifted filtration. -/
theorem le_stoppedShiftFiltration
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    ℱ 0 ≤ stoppedShiftFiltration ℱ r hr t := by
  rw [← IsStoppingTime.measurableSpace_const ℱ 0]
  exact (isStoppingTime_const ℱ 0).measurableSpace_mono
    (isStoppingTime_nnreal_add_const hr t) (fun ω => by simp)

/-- The joint future-law factorization gives independence of a shifted
increment from the original filtration stopped at `r+s`. -/
theorem brownianFuture_increment_indep_stoppedShiftFiltration_of_deterministic
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → E}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hLaw : ∀ a : ℝ≥0, IdentDistrib (brownianFuture B (fun _ => a)) (fun ω t => B t ω) P P)
    (hInd : ∀ a : ℝ≥0,
      Indep (MeasurableSpace.comap (brownianFuture B (fun _ => a)) inferInstance) (ℱ a) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
        (fun ω => brownianFuture B r ω t - brownianFuture B r ω s) inferInstance)
      (stoppedShiftFiltration ℱ r hr s) P := by
  refine indep_of_indep_of_le_left
    (brownianFuture_indep_of_stoppingTime_of_deterministic hBm hBc hLaw hInd
      (isStoppingTime_nnreal_add_const hr s)) ?_
  apply measurable_iff_comap_le.mp
  have hEval : (fun ω => brownianFuture B r ω t - brownianFuture B r ω s) =
      (fun p : ℝ≥0 → E => p (t - s)) ∘ brownianFuture B (fun ω => r ω + s) := by
    funext ω
    simp only [brownianFuture, Function.comp_apply, sub_sub_sub_cancel_right, add_assoc,
      add_tsub_cancel_of_le hst]
  rw [hEval]
  exact (measurable_pi_apply (t - s)).comp (measurable_iff_comap_le.mpr le_rfl)

/-- The scalar Brownian increment at elapsed times `s,t` is independent
of the original filtration stopped at `r+s`. -/
theorem brownianFuture_increment_indep_stoppedShiftFiltration
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
        (fun ω => brownianFuture B r ω t - brownianFuture B r ω s) inferInstance)
      (stoppedShiftFiltration ℱ r hr s) P := by
  have hBm (t) : Measurable (B t) := ((hBa t).mono (ℱ.le t)).measurable
  exact brownianFuture_increment_indep_stoppedShiftFiltration_of_deterministic hBm hB.cont
    (brownianFuture_identDistrib_const hB hBm) (brownianFuture_indep_const hBa hind) hr hst

/-- Progressivity on the original filtration gives
strong adaptation of the literal recentered path after a finite clock. -/
theorem brownianFuture_stronglyAdapted_stoppedShiftFiltration_of_progressive
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsStronglyProgressive ℱ B)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    StronglyAdapted (stoppedShiftFiltration ℱ r hr) (fun t ω => brownianFuture B r ω t) := by
  intro t
  have hrt := isStoppingTime_nnreal_add_const hr t
  have hle : hr.measurableSpace ≤ hrt.measurableSpace :=
    hr.measurableSpace_mono hrt (fun ω => WithTop.coe_le_coe.mpr (by simp))
  have ht := measurable_stoppedValue hB hrt
  have h0 := (measurable_stoppedValue hB hr).mono hle le_rfl
  refine Measurable.stronglyMeasurable ?_
  change Measurable[hrt.measurableSpace] _
  convert ht.sub h0 using 1
  funext ω
  simp only [stoppedValue, Pi.sub_apply, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe, brownianFuture]

/-- With original ambient null events already measurable initially, almost
sure continuity suffices for strong adaptation of the actual shifted
driver, including its values on the exceptional samples. -/
theorem brownianFuture_stronglyAdapted_stoppedShiftFiltration
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ}
    (hBa : StronglyAdapted ℱ B) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    StronglyAdapted (stoppedShiftFiltration ℱ r hr) (fun t ω => brownianFuture B r ω t) := by
  classical
  let G : Set Ω := {ω | Continuous (B · ω)}
  have hN : P Gᶜ = 0 := ae_iff.mp hBc
  have hG : MeasurableSet[ℱ 0] G := (hNull _ hN).of_compl
  let C (t : ℝ≥0) := G.piecewise (B t) 0
  have hCa : StronglyAdapted ℱ C := fun t =>
    (hBa t).piecewise (ℱ.mono (zero_le : 0 ≤ t) _ hG) stronglyMeasurable_const
  have hCc (ω : Ω) : Continuous (C · ω) := by
    by_cases hω : ω ∈ G
    · change Continuous (B · ω) at hω
      simpa only [C, piecewise_eq_of_mem G _ _ hω] using hω
    · simp only [C, piecewise_eq_of_notMem G _ _ hω, Pi.zero_apply, continuous_const]
  have hY := brownianFuture_stronglyAdapted_stoppedShiftFiltration_of_progressive
    (hCa.isStronglyProgressive_of_continuous hCc) hr
  intro t
  apply Measurable.stronglyMeasurable
  intro S hS
  change MeasurableSet[stoppedShiftFiltration ℱ r hr t]
    ((fun ω => brownianFuture B r ω t) ⁻¹' S)
  have hSplit : (fun ω => brownianFuture B r ω t) ⁻¹' S =
      ((fun ω => brownianFuture C r ω t) ⁻¹' S ∩ G) ∪
        ((fun ω => brownianFuture B r ω t) ⁻¹' S ∩ Gᶜ) := by
    ext ω
    by_cases hω : ω ∈ G <;> simp [hω, brownianFuture, C]
  rw [hSplit]
  exact ((hY t).measurable hS).inter (le_stoppedShiftFiltration hr t _ hG) |>.union
    (le_stoppedShiftFiltration hr t _ (hNull _ (measure_mono_null inter_subset_right hN)))

/-- The actual shifted process is Brownian and satisfies the driver
contract on the shifted filtration. -/
theorem brownianFuture_contract_of_stoppingTime
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    let C := fun t ω => brownianFuture B r ω t
    let ℱr := stoppedShiftFiltration ℱ r hr
    IsBrownianReal C P ∧ StronglyAdapted ℱr C ∧
      (∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance)
        (ℱr s) P) ∧
      (∀ N : Set Ω, P N = 0 → MeasurableSet[ℱr 0] N) :=
  ⟨brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr,
    brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr,
    fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst,
    fun N hN => le_stoppedShiftFiltration hr 0 N (hNull N hN)⟩

end InterlacingDiffusions.Stochastic
