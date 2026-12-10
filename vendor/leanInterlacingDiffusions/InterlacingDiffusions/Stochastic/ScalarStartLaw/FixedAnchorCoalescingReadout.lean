module

public import InterlacingDiffusions.Kernel.CoalescingPathMergeDelete
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppingCountable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Continuous-path readout and stopped information at the actual first free
collision. These definitions preserve the original priority and deletion. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions.Stochastic.ScalarStartLaw
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- The coalescing path evaluation with both time and sample variable. -/
theorem measurable_coalescingPaths_uncurry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ)
    (hm : ∀ i t, Measurable (X i t))
    (hc : ∀ i ω, Continuous (fun t => X i t ω)) :
    Measurable (Function.uncurry (coalescingPaths X)) := by
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have ha : ∀ i, StronglyAdapted ℱ (X i) := fun i t => (hm i t).stronglyMeasurable
  exact measurable_uncurry_of_continuous_of_measurable (coalescingPaths_continuous X hc)
    (fun t => ((coalescingPaths_stronglyAdapted ℱ X ha hc t).mono (ℱ.le t)).measurable)

private theorem priorityCoalescingPath_congr_sample {Ω Ω' : Type*}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℕ → ℝ≥0 → Ω' → ℝ) (ω : Ω) (ω' : Ω')
    (hEq : ∀ i t, X i t ω = Y i t ω') (T : ℝ≥0) (i : ℕ) :
    ∀ t, priorityCoalescingPath X T i t ω = priorityCoalescingPath Y T i t ω' := by
  classical
  induction i with
  | zero => exact hEq 0
  | succ i ih =>
    intro t
    simp only [priorityCoalescingPath, mergeSecondPath]
    have he : ω ∈ pathMeetingEvent (priorityCoalescingPath X T i) (X (i+1)) (min t T) ↔
        ω' ∈ pathMeetingEvent (priorityCoalescingPath Y T i) (Y (i+1)) (min t T) := by
      simp only [pathMeetingEvent, mem_ofPred_eq, ih, hEq]
    rw [if_congr he (ih t) (hEq (i+1) t)]

/-- The priority functional depends only on the array of observed sample
paths, even when the underlying sample spaces differ. -/
theorem coalescingPaths_congr_sample {Ω Ω' : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (Y : Fin n → ℝ≥0 → Ω' → ℝ)
    (ω : Ω) (ω' : Ω') (hEq : ∀ i t, X i t ω = Y i t ω') (t : ℝ≥0) :
    coalescingPaths X t ω = coalescingPaths Y t ω' := by
  ext i
  apply priorityCoalescingPath_congr_sample _ _ _ _ _ t i.val t
  intro j u
  by_cases hj : j < n
  · simpa only [finiteFreePathExtension, dite_eq_left hj] using hEq ⟨j,hj⟩ u
  · simp only [finiteFreePathExtension, dite_eq_right hj]

/-- Evaluate the priority coalescing system after applying the same
continuous state transformation to each surviving free path. -/
def coalescingDeleteReadout {n : ℕ} (g : ℝ → ℝ) (hg : Continuous g) (p : Fin n)
    (w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) (i : Fin n) : ContinuousMap ℝ≥0 ℝ where
  toFun t := coalescingPaths
    (fun (j : Fin n) s W => g (W (p.succ.succAbove j) s)) t w i
  continuous_toFun := by
    let X (j : Fin n) (t : ℝ≥0) (W : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) :=
      g (W (p.succ.succAbove j) t)
    have hc (j : Fin n) (W : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) :
        Continuous (fun t => X j t W) := hg.comp (W (p.succ.succAbove j)).continuous
    exact (continuous_apply i).comp (coalescingPaths_continuous X hc w)

theorem measurable_coalescingDeleteReadout {n : ℕ} (g : ℝ → ℝ) (hg : Continuous g)
    (p : Fin n) : Measurable (coalescingDeleteReadout g hg p) := by
  let Ω := Fin (n+1) → ContinuousMap ℝ≥0 ℝ
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  let X (i : Fin n) (t : ℝ≥0) (w : Ω) := g (w (p.succ.succAbove i) t)
  have ha : ∀ i, StronglyAdapted ℱ (X i) := by
    intro i t
    have hEval : Measurable (fun w : Ω => w (p.succ.succAbove i) t) :=
      (ContinuousMap.measurable_eval (Y := ℝ) t).comp (measurable_pi_apply (p.succ.succAbove i))
    exact (hg.measurable.comp hEval).stronglyMeasurable
  have hc (i : Fin n) (w : Ω) : Continuous (fun t => X i t w) :=
    hg.comp (w (p.succ.succAbove i)).continuous
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply i).comp
    (((coalescingPaths_stronglyAdapted ℱ X ha hc t).mono (ℱ.le t)).measurable)

/-- The actual priority paths restricted to the surviving coordinates and
shifted by the supplied sample clock. -/
def coalescingStoppedSurvivorPath {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (r : Ω → ℝ≥0) (p : Fin n) (ω : Ω) (i : Fin n) : ContinuousMap ℝ≥0 ℝ where
  toFun t := coalescingPaths X (r ω+t) ω (p.succ.succAbove i)
  continuous_toFun := (continuous_apply (p.succ.succAbove i)).comp
    ((coalescingPaths_continuous X hc ω).comp (continuous_const.add continuous_id))

theorem measurable_coalescingStoppedSurvivorPath {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (hm : ∀ i t, Measurable (X i t))
    {r : Ω → ℝ≥0} (hr : Measurable r) (p : Fin n) :
    Measurable (coalescingStoppedSurvivorPath X hc r p) := by
  have hPath := measurable_coalescingPaths_uncurry X hm hc
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply (p.succ.succAbove i)).comp
    (hPath.comp ((hr.add measurable_const).prodMk measurable_id))

/-- The adjacent collision pair is determined by the actual stopped
coordinates, hence belongs to the stopped sigma algebra. -/
theorem measurableSet_firstCollisionAdjacentEvent_stopped
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i))
    (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (p : Fin n)
    (hr : IsStoppingTime ℱ
      (fun ω => (cappedCollisionTime (fun t ω i => X i t ω) T ω : WithTop ℝ≥0))) :
    MeasurableSet[hr.measurableSpace] (firstCollisionAdjacentEvent X T p) := by
  let r := cappedCollisionTime (fun t ω i => X i t ω) T
  have hval (i : Fin (n+1)) : Measurable[hr.measurableSpace] (fun ω => X i (r ω) ω) := by
    rw [← stoppedShiftFiltration_zero hr]
    have h := stoppedShiftIntegrand_adapted_of_progressive (X i)
      ((ha i).isStronglyProgressive_of_continuous (hc i)) hr 0
    have he : stoppedShiftIntegrand (X i) r 0 = fun ω => X i (r ω) ω := by
      funext ω
      simp only [stoppedShiftIntegrand, add_zero]
    rw [← he]
    exact h.measurable
  let : MeasurableSpace Ω := hr.measurableSpace
  exact measurableSet_eq_fun (hval p.castSucc) (hval p.succ)

/-- The deterministically selected adjacent pair is also measurable at the
actual collision stop, including coincident pairs at the terminal cap. -/
theorem measurableSet_firstCollisionPairEvent_stopped
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i))
    (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (p : Fin n)
    (hr : IsStoppingTime ℱ
      (fun ω => (cappedCollisionTime (fun t ω i => X i t ω) T ω : WithTop ℝ≥0))) :
    MeasurableSet[hr.measurableSpace] (firstCollisionPairEvent X T p) := by
  have hA i := measurableSet_firstCollisionAdjacentEvent_stopped ℱ X ha hc T i hr
  have he : firstCollisionPairEvent X T p =
      firstCollisionAdjacentEvent X T p ∩
        (⋂ i : Fin n, ⋂ (_ : i < p), (firstCollisionAdjacentEvent X T i)ᶜ) := by
    ext ω
    simp only [firstCollisionPairEvent, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [he]
  exact (hA p).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hA i).compl)

end InterlacingDiffusions.Stochastic
