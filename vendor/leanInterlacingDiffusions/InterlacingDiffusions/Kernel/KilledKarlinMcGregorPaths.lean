module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorAlgebra
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit

/-! Actual continuous-path collision geometry for the conditional killed
Karlin–McGregor bridge. These clocks concern collision on the full real line;
physical endpoint killing requires its own scalar construction. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open LaguerreGeneral.Internal
open scoped NNReal BigOperators

namespace InterlacingDiffusions

/-- A continuous nonnegative sensor with zero set precisely the collision set. -/
def collisionSensor {n : ℕ} (z : Fin n → ℝ) : ℝ := vandermonde z ^ 2

/-- The actual collision event up to and including the terminal time. -/
def collisionEvent {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ∃ s, s ≤ T ∧ ¬ Function.Injective (X s ω)}

/-- First collision capped at T, defined by the actual closed-hit infimum. -/
def cappedCollisionTime {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  boundedClosedExitTime (fun s ω => collisionSensor (X s ω)) T

theorem continuous_collisionSensor {n : ℕ} : Continuous (@collisionSensor n) := by
  unfold collisionSensor
  simp_rw [vandermonde_eq_prod]
  fun_prop

theorem collisionSensor_pos_iff {n : ℕ} (z : Fin n → ℝ) :
    0 < collisionSensor z ↔ Function.Injective z := by
  change 0 < (Matrix.vandermonde z).det ^ 2 ↔ _
  rw [sq_pos_iff, Matrix.det_vandermonde_ne_zero_iff]

theorem collisionSensor_nonpos_iff {n : ℕ} (z : Fin n → ℝ) :
    collisionSensor z ≤ 0 ↔ ¬ Function.Injective z := by
  rw [← not_lt, collisionSensor_pos_iff]

theorem cappedCollisionTime_le {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω) :
    cappedCollisionTime X T ω ≤ T := boundedClosedExitTime_le _ _ _

/-- Every coordinate is distinct strictly before the actual capped collision. -/
theorem injective_before_cappedCollisionTime {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    {s : ℝ≥0} (hs : s < cappedCollisionTime X T ω) :
    Function.Injective (X s ω) :=
  (collisionSensor_pos_iff _).mp (boundedClosedExitTime_before _ _ _ _ hs)

/-- The closed-hit infimum is attained on the collision event, including when
first collision is exactly T. -/
theorem not_injective_at_cappedCollisionTime {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hω : ω ∈ collisionEvent X T) :
    ¬ Function.Injective (X (cappedCollisionTime X T ω) ω) := by
  by_cases hlt : cappedCollisionTime X T ω < T
  · exact (collisionSensor_nonpos_iff _).mp
      (boundedClosedExitTime_touch _ T ω (continuous_collisionSensor.comp hc) hlt)
  · have heq : cappedCollisionTime X T ω = T :=
      le_antisymm (cappedCollisionTime_le X T ω) (le_of_not_gt hlt)
    obtain ⟨s, hs, hXs⟩ := hω
    have hle : cappedCollisionTime X T ω ≤ s := by
      apply csInf_le ⟨0, fun _ _ => bot_le⟩
      exact Or.inl ⟨hs, (collisionSensor_nonpos_iff _).mpr hXs⟩
    have hsT : s = T := le_antisymm hs (heq ▸ hle)
    simpa only [heq, hsT] using hXs

/-- Continuous paths started strictly ordered stay in that same chamber on the
actual no-collision event. This uses the intermediate value theorem, rather
than postulating order preservation. -/
theorem strictMono_of_no_collision {n : ℕ} (X : ℝ≥0 → Fin n → ℝ)
    (hc : Continuous X) (h0 : StrictMono (X 0)) (T : ℝ≥0)
    (hcollision : ∀ s, s ≤ T → Function.Injective (X s)) : StrictMono (X T) := by
  intro i j hij
  by_contra! hbad
  let g : ℝ≥0 → ℝ := fun s => X s j - X s i
  have hgc : Continuous g := (continuous_apply j |>.comp hc).sub
    (continuous_apply i |>.comp hc)
  have hg0 : 0 < g 0 := sub_pos.mpr (h0 hij)
  have hgT : g T ≤ 0 := sub_nonpos.mpr hbad
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (show (0 : ℝ≥0) ≤ T from bot_le)
    hgc.continuousOn ⟨hgT, hg0.le⟩
  have heq : X s j = X s i := sub_eq_zero.mp hgs
  exact hij.ne' (hcollision s hs.2 heq)

/-- The concrete collision clock is a genuine bounded stopping time under the
same all-path-continuity/strong-adaptation assumptions as the checked raw
closed-exit theorem. -/
theorem cappedCollisionTime_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω)) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (cappedCollisionTime X T ω : WithTop ℝ≥0)) := by
  exact Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
    (fun t => continuous_collisionSensor.comp_stronglyMeasurable (ha t))
    (fun ω => continuous_collisionSensor.comp (hc ω)) T

/-- The literal collision event is detected by the existing countable closed
prefix event on every continuous path. -/
theorem collisionEvent_eq_closedPrefixEvent {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (hc : ∀ ω, Continuous (fun s => X s ω)) :
    collisionEvent X T = closedPrefixEvent (fun s ω => collisionSensor (X s ω)) T := by
  ext ω
  rw [closedPrefixEvent_iff (fun s ω => collisionSensor (X s ω)) T ω
    (continuous_collisionSensor.comp (hc ω))]
  simp only [collisionEvent, mem_ofPred_eq, collisionSensor_nonpos_iff]

/-- Measurability of the actual closed collision event requires no completion
or right continuity of the filtration. -/
theorem measurableSet_collisionEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω)) (T : ℝ≥0) :
    MeasurableSet[ℱ T] (collisionEvent X T) := by
  rw [collisionEvent_eq_closedPrefixEvent X T hc]
  exact closedPrefixEvent_measurable ℱ _
    (fun t => continuous_collisionSensor.comp_stronglyMeasurable (ha t)) T

/-- At a strictly ordered start the actual capped first collision is positive
for every positive horizon. -/
theorem cappedCollisionTime_pos {Ω : Type*} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) {T : ℝ≥0} (hT : 0 < T) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (h0 : StrictMono (X 0 ω)) :
    0 < cappedCollisionTime X T ω := by
  by_contra! h
  have heq : cappedCollisionTime X T ω = 0 := le_antisymm h bot_le
  have hn := boundedClosedExitTime_touch (fun s ω => collisionSensor (X s ω)) T ω
    (continuous_collisionSensor.comp hc) (show cappedCollisionTime X T ω < T from heq ▸ hT)
  have hp := (collisionSensor_pos_iff (X 0 ω)).mpr h0.injective
  change collisionSensor (X (cappedCollisionTime X T ω) ω) ≤ 0 at hn
  rw [heq] at hn
  exact (not_le_of_gt hp) hn

end InterlacingDiffusions
