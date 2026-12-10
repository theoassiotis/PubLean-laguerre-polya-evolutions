module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryTimeIntegral
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExtendStartKernel
public import Mathlib.MeasureTheory.Measure.Sub

/-! The uncapped compact killed marginals increase to the actual lifetime
marginal. The finite cap and the spatial exhaustion are compared on their
original Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
  {E : ScalarInteriorExhaustion I c}

/-- An actual uncapped compact family at every spatial stage of the common
exhaustion. -/
def UncappedSpatialStages (E : ScalarInteriorExhaustion I c)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) :=
  ∀ n, UncappedCompactScalarKernelFamily a b (E.lower n) (E.upper n) hB ℱ hBa hind

namespace UncappedSpatialStages

variable (U : UncappedSpatialStages E hB ℱ hBa hind a b)
  (R : ScalarDiffusionRegularOn a b I)

/-- The zero-extended actual uncapped spatial-stage kernel. -/
def kernel (n : ℕ) : Kernel (ℝ × ℝ≥0) ℝ :=
  extendStartKernel measurableSet_Ioo ((U n).kernel R (E.inside n))

theorem kernel_mass_le_one (n : ℕ) (q : ℝ × ℝ≥0) : U.kernel R n q univ ≤ 1 :=
  extendStartKernel_mass_le_one measurableSet_Ioo _ ((U n).kernel_mass_le_one R (E.inside n)) q

theorem kernel_eq_stage_of_lt (n k : ℕ) (q : ℝ × ℝ≥0)
    (hx : q.1 ∈ Ioo (E.lower n) (E.upper n)) (ht : q.2 < scalarInteriorHorizon k) :
    U.kernel R n q = (U n k).kernel (⟨q.1, hx⟩, q.2) :=
  (extendStartKernel_apply_of_mem measurableSet_Ioo _ q hx).trans
    ((U n).kernel_eq_stage_of_lt R (E.inside n) ⟨q.1, hx⟩ q.2 k ht)

theorem kernel_eq_zero_of_notMem (n : ℕ) (q : ℝ × ℝ≥0)
    (hx : q.1 ∉ Ioo (E.lower n) (E.upper n)) : U.kernel R n q = 0 :=
  extendStartKernel_apply_of_notMem measurableSet_Ioo _ q hx

theorem kernel_monotone (q : ℝ × ℝ≥0) : Monotone (fun n => U.kernel R n q) := by
  intro n m hnm
  dsimp only
  by_cases hn : q.1 ∈ Ioo (E.lower n) (E.upper n)
  · have hm := stage_inside hnm hn
    obtain ⟨k, hk⟩ := scalarInteriorHorizon_covers q.2
    rw [U.kernel_eq_stage_of_lt R n k q hn hk, U.kernel_eq_stage_of_lt R m k q hm hk,
      CompactScalarKernelFamily.kernel_apply, CompactScalarKernelFamily.kernel_apply]
    exact killedLaw_mono_of_nested R (E.lower_antitone hnm) hn.2 hn.1 (E.upper_monotone hnm)
      (E.inside m) (scalarInteriorHorizon_pos k) (scalarInteriorHorizon_pos k) le_rfl
      ((U n k).stopped ⟨q.1, hn⟩) ((U m k).stopped ⟨q.1, hm⟩)
      ((U n k).cap ⟨q.1, hn⟩) ((U m k).cap ⟨q.1, hm⟩)
      ((U n k).bounded ⟨q.1, hn⟩) ((U m k).bounded ⟨q.1, hm⟩) q.2
  · rw [U.kernel_eq_zero_of_notMem R n q hn]
    apply Measure.le_iff.mpr
    intro S _
    simp

end UncappedSpatialStages

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- Genuine spatial exhaustion with no remaining time cap. The
comparison is between actual scalar SDE laws on the same Brownian basis. -/
theorem realStartKernel_eq_iSup_uncapped
    (U : UncappedSpatialStages E hB ℱ hBa hind a b)
    (q : ℝ × ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.realStartKernel R q S = ⨆ n, U.kernel R n q S := by
  classical
  by_cases hq : q.1 ∈ I
  · let x : I := ⟨q.1, hq⟩
    rw [F.realStartKernel_apply_of_mem R q hq,
      killedLaw_eq_iSup_stageLaw E F.stages R x (startingStage E x)
        (mem_startingStage E x) (F.interior x) q.2 hS]
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : q.1 ∈ Ioo (E.lower n) (E.upper n)
      · obtain ⟨k, hk⟩ := scalarInteriorHorizon_covers q.2
        let m := max n k
        have hnm : n ≤ m := le_max_left _ _
        have ht : q.2 < scalarInteriorHorizon m :=
          hk.trans_le (scalarInteriorHorizon_monotone (le_max_right n k))
        apply le_iSup_of_le n
        rw [stageLaw, dite_eq_left hn, U.kernel_eq_stage_of_lt R n m q hn ht,
          CompactScalarKernelFamily.kernel_apply, CompactScalarKernelFamily.kernel_apply]
        exact killedLaw_mono_of_nested R le_rfl hn.2 hn.1 le_rfl (E.inside n)
          (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos m)
          (scalarInteriorHorizon_monotone hnm)
          ((F.stages n).stopped ⟨q.1, hn⟩) ((U n m).stopped ⟨q.1, hn⟩)
          ((F.stages n).cap ⟨q.1, hn⟩) ((U n m).cap ⟨q.1, hn⟩)
          ((F.stages n).bounded ⟨q.1, hn⟩) ((U n m).bounded ⟨q.1, hn⟩) q.2 S
      · simp [stageLaw, show x.val ∉ Ioo (E.lower n) (E.upper n) from hn]
    · apply iSup_le
      intro n
      by_cases hn : q.1 ∈ Ioo (E.lower n) (E.upper n)
      · obtain ⟨k, hk⟩ := scalarInteriorHorizon_covers q.2
        let m := max n k
        have hnm : n ≤ m := le_max_left _ _
        have hm := stage_inside hnm hn
        apply le_iSup_of_le m
        rw [U.kernel_eq_stage_of_lt R n k q hn hk, stageLaw, dite_eq_left hm,
          CompactScalarKernelFamily.kernel_apply, CompactScalarKernelFamily.kernel_apply]
        exact killedLaw_mono_of_nested R (E.lower_antitone hnm) hn.2 hn.1 (E.upper_monotone hnm)
          (E.inside m) (scalarInteriorHorizon_pos k) (scalarInteriorHorizon_pos m)
          (scalarInteriorHorizon_monotone (le_max_right n k))
          ((U n k).stopped ⟨q.1, hn⟩) ((F.stages m).stopped ⟨q.1, hm⟩)
          ((U n k).cap ⟨q.1, hn⟩) ((F.stages m).cap ⟨q.1, hm⟩)
          ((U n k).bounded ⟨q.1, hn⟩) ((F.stages m).bounded ⟨q.1, hm⟩) q.2 S
      · simp [U.kernel_eq_zero_of_notMem R n q hn]
  · rw [F.realStartKernel_apply_of_notMem R q hq, Measure.coe_zero, Pi.zero_apply]
    symm
    apply iSup_eq_bot.mpr
    intro n
    rw [U.kernel_eq_zero_of_notMem R n q (fun h => hq (E.inside n (Ioo_subset_Icc_self h))),
      Measure.coe_zero, Pi.zero_apply]
    rfl

theorem uncappedKernel_le_realStartKernel
    (U : UncappedSpatialStages E hB ℱ hBa hind a b) (n : ℕ) (q : ℝ × ℝ≥0) :
    U.kernel R n q ≤ F.realStartKernel R q := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [F.realStartKernel_eq_iSup_uncapped R U q hS]
  exact le_iSup (fun m => U.kernel R m q S) n

private theorem norm_integral_sub_integral_le_mass_sub
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hle : μ ≤ ν) (g : ℝ →ᵇ ℝ) :
    ‖(∫ y, g y ∂μ) - ∫ y, g y ∂ν‖ ≤ ‖g‖ * (ν.real univ - μ.real univ) := by
  have hEq : (∫ y, g y ∂ν) = (∫ y, g y ∂(ν - μ)) + ∫ y, g y ∂μ := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hle]
    exact integral_add_measure (g.integrable _) (g.integrable _)
  calc
    _ = ‖∫ y, g y ∂(ν - μ)‖ := by
      rw [hEq, add_comm (∫ y, g y ∂(ν - μ)), sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    _ ≤ ‖g‖ * (ν - μ).real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall g.norm_coe_le_norm)
    _ = _ := by
      rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hle,
        ENNReal.toReal_sub_of_le (hle univ) (measure_ne_top ν univ)]
      rfl

/-- The uncapped spatial-stage expectations converge for every bounded
continuous test at every start and time. The mass of the ordered difference
bounds the error, including signed tests. -/
theorem integral_uncappedKernel_tendsto
    (U : UncappedSpatialStages E hB ℱ hBa hind a b) (q : ℝ × ℝ≥0) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, g y ∂U.kernel R n q) atTop
      (𝓝 (∫ y, g y ∂F.realStartKernel R q)) := by
  let ν := F.realStartKernel R q
  let μ (n : ℕ) := U.kernel R n q
  have hν : ν univ < ⊤ := (F.realStartKernel_mass_le_one R q).trans_lt ENNReal.one_lt_top
  let : IsFiniteMeasure ν := ⟨hν⟩
  have hm : Tendsto (fun n => μ n univ) atTop (𝓝 (ν univ)) := by
    change Tendsto (fun n => U.kernel R n q univ) atTop (𝓝 (F.realStartKernel R q univ))
    rw [F.realStartKernel_eq_iSup_uncapped R U q MeasurableSet.univ]
    exact tendsto_atTop_iSup fun n m hnm => (U.kernel_monotone R q hnm) univ
  have hr : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) :=
    (ENNReal.continuousAt_toReal hν.ne).tendsto.comp hm
  have hh' := ((tendsto_const_nhds (x := ν.real univ)).sub hr).const_mul ‖g‖
  have hh : Tendsto (fun n => ‖g‖ * (ν.real univ - (μ n).real univ)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using hh'
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
  rw [dist_eq_norm]
  let : IsFiniteMeasure (μ n) := ⟨(U.kernel_mass_le_one R n q).trans_lt ENNReal.one_lt_top⟩
  exact norm_integral_sub_integral_le_mass_sub (F.uncappedKernel_le_realStartKernel R U n q) g


end LifetimeScalarKernelFamily

/-- Every compact spatial stage admits the genuine uncapped construction
under precisely the source regularity hypothesis. -/
theorem exists_uncappedSpatialStages_of_regular
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (E : ScalarInteriorExhaustion I c) :
    Nonempty (UncappedSpatialStages E hB ℱ hBa hind a b) := by
  have hex (n : ℕ) : Nonempty (UncappedCompactScalarKernelFamily a b (E.lower n) (E.upper n)
      hB ℱ hBa hind) := by
    obtain ⟨A, C, hAl, huC, hI⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact exists_uncappedCompactScalarKernelFamily_of_regular hB ℱ hBa hind hnull R A
      (E.lower n) (E.upper n) C c hc hAl ((E.lower_initial n).trans (E.upper_initial n)) huC hI
  exact ⟨fun n => (hex n).some⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
