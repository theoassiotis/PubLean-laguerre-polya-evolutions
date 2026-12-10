module
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
/-! Actual adapted strictly separated moving walls on a live cutoff prefix.
The nonnegative control C starts at zero for initial gaps at least 2δ. The actual
closed-exit clock hits NONPOSITIVE sensors, so the sensor is explicitly 1-C.
Freezing the level at this genuine stopping time supplies globally ordered walls
without assuming that the original level remains ordered after the cutoff.
The endpoint argument follows the general pathwise before/closure proof in
the bundled LaguerreEvolution library,
JacobiClosedGapExit.boundedClosedExitTime_nonneg_through; no Jacobi input is used.
No interlacing diffusion construction, killing extension or exit-limit claim. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Nonnegative adjacent-gap control; a gap at most δ contributes at least one. -/
def adjacentGapControl {n : ℕ} (δ : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, max 0 (2 - (z i.succ - z i.castSucc) / δ)

/-- The actual raw clock hits a nonpositive sensor, so its sensor is 1 minus
our nonnegative gap control. -/
def interlacingGapSensor {Ω : Type*} {n : ℕ} (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => 1 - adjacentGapControl δ (Y t ω)

/-- The actual capped closed exit of the literal nonpositive-hit sensor. -/
def interlacingGapExit {Ω : Type*} {n : ℕ} (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  boundedClosedExitTime (interlacingGapSensor δ Y) T

/-- Stop the supplied level, retaining its live prefix and freezing its walls. -/
def stoppedInterlacingWalls {Ω : Type*} {n : ℕ} (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (T : ℝ≥0) :
    ℝ≥0 → Ω → Fin (n + 1) → ℝ :=
  fun t ω => Y (min t (interlacingGapExit δ Y T ω)) ω


set_option backward.isDefEq.respectTransparency false in
theorem adjacentGapControl_continuous {n : ℕ} (δ : ℝ) : Continuous (@adjacentGapControl n δ) := by
  unfold adjacentGapControl
  fun_prop

set_option backward.isDefEq.respectTransparency false in
theorem adjacentGapControl_properties {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (z : Fin (n + 1) → ℝ) :
    0 ≤ adjacentGapControl δ z ∧
    ((∀ i : Fin n, 2 * δ ≤ z i.succ - z i.castSucc) → adjacentGapControl δ z = 0) ∧
    (∀ i : Fin n, z i.succ - z i.castSucc ≤ δ → 1 ≤ adjacentGapControl δ z) ∧
    (adjacentGapControl δ z ≤ 1 → ∀ i : Fin n, δ ≤ z i.succ - z i.castSucc) := by
  have hnonneg : 0 ≤ adjacentGapControl δ z := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  have hterm (i : Fin n) : max 0 (2 - (z i.succ - z i.castSucc) / δ) ≤ adjacentGapControl δ z := by
    unfold adjacentGapControl
    exact Finset.single_le_sum
      (f := fun j : Fin n => max 0 (2 - (z j.succ - z j.castSucc) / δ))
      (fun j _ => le_max_left _ _) (Finset.mem_univ i)
  refine ⟨hnonneg, ?_, ?_, ?_⟩
  · intro hinit
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_left
    have hdiv : 2 ≤ (z i.succ - z i.castSucc) / δ := (le_div_iff₀ hδ).mpr (hinit i)
    linarith only [hdiv]
  · intro i hi
    have hdiv : (z i.succ - z i.castSucc) / δ ≤ 1 := (div_le_one hδ).mpr hi
    have hmax := le_max_right (0 : ℝ) (2 - (z i.succ - z i.castSucc) / δ)
    linarith only [hdiv, hmax, hterm i]
  · intro hc i
    have hmax := le_max_right (0 : ℝ) (2 - (z i.succ - z i.castSucc) / δ)
    have hdiv : 1 ≤ (z i.succ - z i.castSucc) / δ := by linarith only [hmax, hterm i, hc]
    simpa only [one_mul] using (le_div_iff₀ hδ).mp hdiv

theorem interlacingGapControl_process {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) :
    StronglyAdapted ℱ (fun t ω => adjacentGapControl δ (Y t ω)) ∧
    (∀ ω, Continuous (fun t => adjacentGapControl δ (Y t ω))) ∧
    StronglyAdapted ℱ (interlacingGapSensor δ Y) ∧
    (∀ ω, Continuous (fun t => interlacingGapSensor δ Y t ω)) := by
  have hCa : StronglyAdapted ℱ (fun t ω => adjacentGapControl δ (Y t ω)) := fun t =>
    (adjacentGapControl_continuous δ).comp_stronglyMeasurable (hYa t)
  have hCc (ω) : Continuous (fun t => adjacentGapControl δ (Y t ω)) :=
    (adjacentGapControl_continuous δ).comp (hYc ω)
  exact ⟨hCa, hCc, fun t => stronglyMeasurable_const.sub (hCa t),
    fun ω => continuous_const.sub (hCc ω)⟩

theorem interlacingGapExit_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (interlacingGapExit δ Y T ω : WithTop ℝ≥0)) := by
  obtain ⟨_, _, hqa, hqc⟩ := interlacingGapControl_process ℱ δ Y hYa hYc
  exact boundedClosedExitTime_isStoppingTime_of_continuous ℱ (interlacingGapSensor δ Y) hqa hqc T

private theorem closedExit_sensor_nonneg_through {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => f s ω))
    (h0 : 0 ≤ f 0 ω) (s : ℝ≥0) (hs : s ≤ boundedClosedExitTime f T ω) :
    0 ≤ f s ω := by
  by_cases hr : boundedClosedExitTime f T ω = 0
  · have hs0 : s = 0 := le_antisymm (hr ▸ hs) bot_le
    simpa only [hs0] using h0
  have hm : MapsTo (fun r => f r ω) (Ico 0 (boundedClosedExitTime f T ω)) (Ici 0) :=
    fun r hr => (boundedClosedExitTime_before f T ω r hr.2).le
  apply hm.closure_left hc isClosed_Ici
  rw [closure_Ico (Ne.symm hr)]
  exact ⟨bot_le, hs⟩

theorem interlacingGapExit_gaps {Ω : Type*} {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hinit : ∀ ω (i : Fin n), 2 * δ ≤ Y 0 ω i.succ - Y 0 ω i.castSucc)
    (T : ℝ≥0) :
    ∀ ω s, s ≤ interlacingGapExit δ Y T ω → ∀ i : Fin n,
      δ ≤ Y s ω i.succ - Y s ω i.castSucc := by
  intro ω s hs
  have hC0 := (adjacentGapControl_properties δ hδ (Y 0 ω)).2.1 (hinit ω)
  have hqc : Continuous (fun t => interlacingGapSensor δ Y t ω) :=
    continuous_const.sub ((adjacentGapControl_continuous δ).comp (hYc ω))
  have hq0 : 0 ≤ interlacingGapSensor δ Y 0 ω := by
    simp only [interlacingGapSensor, hC0, sub_zero]
    norm_num
  have hq := closedExit_sensor_nonneg_through (interlacingGapSensor δ Y) T ω hqc hq0 s hs
  have hC : adjacentGapControl δ (Y s ω) ≤ 1 := by
    change 0 ≤ 1 - adjacentGapControl δ (Y s ω) at hq
    linarith only [hq]
  exact (adjacentGapControl_properties δ hδ (Y s ω)).2.2.2 hC

theorem stoppedInterlacingWalls_properties {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (δ : ℝ) (hδ : 0 < δ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hinit : ∀ ω (i : Fin n), 2 * δ ≤ Y 0 ω i.succ - Y 0 ω i.castSucc)
    (T : ℝ≥0) :
    (∀ ω, Continuous (fun t => stoppedInterlacingWalls δ Y T t ω)) ∧
    StronglyAdapted ℱ (stoppedInterlacingWalls δ Y T) ∧
    (∀ ω t (i : Fin n), δ ≤ stoppedInterlacingWalls δ Y T t ω i.succ -
      stoppedInterlacingWalls δ Y T t ω i.castSucc) ∧
    (∀ ω t, StrictMono (stoppedInterlacingWalls δ Y T t ω)) ∧
    ∀ ω t, t ≤ interlacingGapExit δ Y T ω → stoppedInterlacingWalls δ Y T t ω = Y t ω := by
  have hstop := interlacingGapExit_isStoppingTime ℱ δ Y hYa hYc T
  have heq : stoppedProcess Y (fun ω => (interlacingGapExit δ Y T ω : WithTop ℝ≥0)) =
      stoppedInterlacingWalls δ Y T := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  have hSa := hYa.stoppedProcess hYc hstop
  rw [heq] at hSa
  have hgap (ω t) (i : Fin n) : δ ≤ stoppedInterlacingWalls δ Y T t ω i.succ -
      stoppedInterlacingWalls δ Y T t ω i.castSucc :=
    interlacingGapExit_gaps δ hδ Y hYc hinit T ω _ (min_le_right t _) i
  refine ⟨fun ω => (hYc ω).comp (continuous_id.min continuous_const), hSa, hgap, ?_, ?_⟩
  · intro ω t
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact sub_pos.mp (lt_of_lt_of_le hδ (hgap ω t i))
  · intro ω t ht
    exact congrArg (fun s => Y s ω) (min_eq_left ht)

end InterlacingDiffusions.Stochastic
