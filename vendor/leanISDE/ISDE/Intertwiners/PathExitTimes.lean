import ISDE.Dynamics
import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! Recursive exits of a continuous observable after a stopping time.
The canonical paths are continuous everywhere, so the original natural
filtration measures the closed prefix event exactly. -/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

private theorem isStoppingTime_bounded_closed_exit {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (f : Time → Ω → ℝ) (ha : StronglyAdapted ℱ f) (hc : ∀ w, Continuous (fun t => f t w))
    (T : Time) : IsStoppingTime ℱ (fun w => (boundedClosedExitTime f T w : WithTop Time)) := by
  intro t
  by_cases ht : t < T
  · have he : {w | (boundedClosedExitTime f T w : WithTop Time) ≤ t} = closedPrefixEvent f t := by
      ext w
      rw [closedPrefixEvent_iff f t w (hc w)]
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      constructor
      · intro h
        exact ⟨_, h, boundedClosedExitTime_touch f T w (hc w) (h.trans_lt ht)⟩
      · rintro ⟨s, hs, hf⟩
        have hb : BddBelow ({r : Time | r ≤ T ∧ f r w ≤ 0} ∪ {T}) := ⟨0, fun _ _ => bot_le⟩
        have hmem : s ∈ ({r : Time | r ≤ T ∧ f r w ≤ 0} ∪ {T}) := Or.inl ⟨hs.trans ht.le,hf⟩
        exact (csInf_le hb hmem).trans hs
    rw [he]
    exact closedPrefixEvent_measurable ℱ f ha t
  · have he : {w | (boundedClosedExitTime f T w : WithTop Time) ≤ t} = univ := by
      ext w
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_univ, iff_true]
      exact (boundedClosedExitTime_le f T w).trans (le_of_not_gt ht)
    rw [he]
    exact @MeasurableSet.univ _ (ℱ t)

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

private def pathExitSensor (g : C(E, ℝ)) (ε : ℝ) (τ : Path E → Time)
    (u : Time) (p : Path E) : ℝ :=
  ε - ‖g (p u) - g (p (min (τ p) u))‖

private theorem continuous_pathExitSensor (g : C(E, ℝ)) (ε : ℝ) (τ : Path E → Time) (p : Path E) :
    Continuous (fun u => pathExitSensor g ε τ u p) :=
  continuous_const.sub (((g.continuous.comp p.continuous).sub
    ((g.continuous.comp p.continuous).comp (continuous_const.min continuous_id))).norm)

private theorem stronglyAdapted_pathExitSensor (g : C(E, ℝ)) (ε : ℝ) {τ : Path E → Time}
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    StronglyAdapted pathFiltration (pathExitSensor g ε τ) := by
  let X (u : Time) (p : Path E) := p u
  have ha : StronglyAdapted pathFiltration X :=
    Filtration.stronglyAdapted_natural (u := X) (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have ht : StronglyAdapted pathFiltration (stoppedProcess X (fun p => (τ p : WithTop Time))) :=
    ha.stoppedProcess (fun p => p.continuous) hτ
  have hY : stoppedProcess X (fun p => (τ p : WithTop Time)) =
      fun u p => p (min (τ p) u) := by
    funext u p
    change p ((min (u : WithTop Time) (τ p : WithTop Time)).untopA) = _
    rw [← WithTop.coe_min]
    rw [min_comm u]
    rfl
  rw [hY] at ht
  intro u
  exact stronglyMeasurable_const.sub (((g.continuous.measurable.comp (ha u).measurable).stronglyMeasurable.sub
    (g.continuous.measurable.comp (ht u).measurable).stronglyMeasurable).norm)

/-- First change of size at least `ε` in the continuous test after `τ`,
capped at `T`. -/
noncomputable def pathTestExitTime (g : C(E, ℝ)) (ε : ℝ) (T : Time) (τ : Path E → Time) : Path E → Time :=
  boundedClosedExitTime (pathExitSensor g ε τ) T

theorem isStoppingTime_pathTestExitTime (g : C(E, ℝ)) (ε : ℝ) (T : Time) {τ : Path E → Time}
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    IsStoppingTime pathFiltration (fun p => (pathTestExitTime g ε T τ p : WithTop Time)) :=
  isStoppingTime_bounded_closed_exit pathFiltration _ (stronglyAdapted_pathExitSensor g ε hτ)
    (continuous_pathExitSensor g ε τ) T

theorem pathTestExitTime_le_cap (g : C(E, ℝ)) (ε : ℝ) (T : Time) (τ : Path E → Time) (p : Path E) :
    pathTestExitTime g ε T τ p ≤ T := boundedClosedExitTime_le _ _ _

theorem le_pathTestExitTime (g : C(E, ℝ)) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (τ : Path E → Time) (p : Path E) (hτ : τ p ≤ T) : τ p ≤ pathTestExitTime g ε T τ p := by
  by_contra! h
  have ht := boundedClosedExitTime_touch (pathExitSensor g ε τ) T p
    (continuous_pathExitSensor g ε τ p) (h.trans_le hτ)
  change pathExitSensor g ε τ (pathTestExitTime g ε T τ p) p ≤ 0 at ht
  simpa [pathExitSensor, min_eq_right h.le, hε.not_ge] using ht

theorem norm_before_pathTestExitTime (g : C(E, ℝ)) (ε : ℝ) (T : Time) (τ : Path E → Time)
    (p : Path E) {s : Time} (hτ : τ p ≤ s) (hs : s < pathTestExitTime g ε T τ p) :
    ‖g (p s) - g (p (τ p))‖ < ε := by
  simpa [pathExitSensor, min_eq_left hτ] using
    boundedClosedExitTime_before (pathExitSensor g ε τ) T p s hs

theorem norm_through_pathTestExitTime (g : C(E, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) (T : Time)
    (τ : Path E → Time) (p : Path E) {s : Time} (hτ : τ p ≤ s) (hs : s ≤ pathTestExitTime g ε T τ p) :
    ‖g (p s) - g (p (τ p))‖ ≤ ε := by
  simpa [pathExitSensor, min_eq_left hτ] using
    boundedClosedExitTime_nonneg_through (pathExitSensor g ε τ) T p
      (continuous_pathExitSensor g ε τ p) (by simpa [pathExitSensor] using hε) s hs

theorem norm_at_pathTestExitTime (g : C(E, ℝ)) {ε : ℝ} (hε : 0 < ε) (T : Time)
    (τ : Path E → Time) (p : Path E) (h : pathTestExitTime g ε T τ p < T) :
    ‖g (p (pathTestExitTime g ε T τ p)) - g (p (τ p))‖ = ε := by
  have hs := le_pathTestExitTime g hε T τ p ?_
  · apply le_antisymm (norm_through_pathTestExitTime g hε.le T τ p hs le_rfl)
    have ht := boundedClosedExitTime_touch (pathExitSensor g ε τ) T p
      (continuous_pathExitSensor g ε τ p) h
    change pathExitSensor g ε τ (pathTestExitTime g ε T τ p) p ≤ 0 at ht
    simpa only [pathExitSensor, min_eq_left hs, sub_nonpos] using ht
  · by_contra! hτ
    have ht := boundedClosedExitTime_touch (pathExitSensor g ε τ) T p
      (continuous_pathExitSensor g ε τ p) h
    have hh : pathTestExitTime g ε T τ p ≤ τ p := (pathTestExitTime_le_cap g ε T τ p).trans hτ.le
    change pathExitSensor g ε τ (pathTestExitTime g ε T τ p) p ≤ 0 at ht
    simpa [pathExitSensor, min_eq_right hh, hε.not_ge] using ht

/-- Successive changes of size `ε` in the test, all capped at `T`. -/
noncomputable def pathTestExitTimes (g : C(E, ℝ)) (ε : ℝ) (T : Time) : ℕ → Path E → Time
  | 0 => fun _ => 0
  | n+1 => pathTestExitTime g ε T (pathTestExitTimes g ε T n)

theorem isStoppingTime_pathTestExitTimes (g : C(E, ℝ)) (ε : ℝ) (T : Time) (n : ℕ) :
    IsStoppingTime pathFiltration (fun p => (pathTestExitTimes g ε T n p : WithTop Time)) := by
  induction n with
  | zero => exact isStoppingTime_const _ 0
  | succ n ih => exact isStoppingTime_pathTestExitTime g ε T ih

theorem pathTestExitTimes_le_cap (g : C(E, ℝ)) (ε : ℝ) (T : Time) (n : ℕ) (p : Path E) :
    pathTestExitTimes g ε T n p ≤ T := by
  cases n with
  | zero => exact zero_le
  | succ n => exact pathTestExitTime_le_cap g ε T _ p

theorem monotone_pathTestExitTimes (g : C(E, ℝ)) {ε : ℝ} (hε : 0 < ε) (T : Time) (p : Path E) :
    Monotone (fun n => pathTestExitTimes g ε T n p) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_pathTestExitTime g hε T _ p (pathTestExitTimes_le_cap g ε T n p)

end ISDE
