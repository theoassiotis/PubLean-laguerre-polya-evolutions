module

public import HuaPickrell.GridKilling
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic

/-! Deterministic dyadic observation grids and closed-set path survival. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HuaPickrell.DyadicKilling

def mesh (T : Time) (k : ℕ) : Time := T / (2 ^ k : ℕ)

def schedule (T : Time) (k : ℕ) : List Time := List.replicate (2 ^ k) (mesh T k)

theorem sum_schedule (T : Time) (k : ℕ) : (schedule T k).sum = T := by
  rw [schedule, List.sum_replicate, nsmul_eq_mul, mesh]
  exact mul_div_cancel₀ T (by positivity)

theorem mem_survives_replicate_iff {E Ω : Type*} (X : Time → Ω → E)
    (U : Set E) (r h : Time) (m : ℕ) (ω : Ω) :
    ω ∈ GridKilling.survives X U r (List.replicate m h) ↔
      ∀ j : ℕ, j < m → X (r + (j + 1 : ℕ) * h) ω ∈ U := by
  induction m generalizing r with
  | zero => simp [GridKilling.survives]
  | succ m ih =>
    simp only [List.replicate_succ, GridKilling.survives, mem_inter_iff, mem_preimage, ih]
    constructor
    · rintro ⟨hfirst, htail⟩ j hj
      cases j with
      | zero => simpa using hfirst
      | succ j =>
        have H := htail j (Nat.lt_of_succ_lt_succ hj)
        have he : r + ((j + 1 + 1 : ℕ) : Time) * h = r + h + ((j + 1 : ℕ) : Time) * h := by
          push_cast
          ring
        rwa [he]
    · intro H
      refine ⟨by simpa using H 0 (by omega), fun j hj => ?_⟩
      have he : r + h + ((j + 1 : ℕ) : Time) * h = r + ((j + 1 + 1 : ℕ) : Time) * h := by
        push_cast
        ring
      rw [he]
      exact H (j + 1) (by omega)

def event {E Ω : Type*} (X : Time → Ω → E) (U : Set E) (T : Time) (k : ℕ) : Set Ω :=
  GridKilling.survives X U 0 (schedule T k)

theorem mem_event_iff {E Ω : Type*} (X : Time → Ω → E) (U : Set E)
    (T : Time) (k : ℕ) (ω : Ω) :
    ω ∈ event X U T k ↔ ∀ j : ℕ, j < 2 ^ k → X ((j + 1 : ℕ) * mesh T k) ω ∈ U := by
  simpa only [event, schedule, zero_add] using mem_survives_replicate_iff X U 0 (mesh T k) (2 ^ k) ω

theorem mesh_succ (T : Time) (k : ℕ) : 2 * mesh T (k + 1) = mesh T k := by
  unfold mesh
  rw [pow_succ, Nat.cast_mul]
  push_cast
  field_simp

theorem event_succ_subset {E Ω : Type*} (X : Time → Ω → E) (U : Set E)
    (T : Time) (k : ℕ) : event X U T (k + 1) ⊆ event X U T k := by
  intro ω hω
  rw [mem_event_iff] at hω ⊢
  intro j hj
  have H := hω (2 * j + 1) (by rw [pow_succ]; omega)
  have he : ((2 * j + 1 + 1 : ℕ) : Time) * mesh T (k + 1) =
      ((j + 1 : ℕ) : Time) * mesh T k := by
    rw [← mesh_succ T k]
    push_cast
    ring
  rwa [he] at H

theorem antitone_event {E Ω : Type*} (X : Time → Ω → E) (U : Set E) (T : Time) :
    Antitone (event X U T) := antitone_nat_of_succ_le (event_succ_subset X U T)

theorem mesh_tendsto_zero (T : Time) : Tendsto (fun k => mesh T k) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  have H := (tendsto_const_nhds (x := (T : ℝ))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1))
  simpa only [mesh, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv, inv_pow, mul_zero, NNReal.coe_zero, NNReal.coe_mul, NNReal.coe_inv,
    NNReal.coe_pow, NNReal.coe_ofNat] using H

theorem mesh_pos {T : Time} (hT : 0 < T) (k : ℕ) : 0 < mesh T k := by
  unfold mesh
  exact div_pos hT (by positivity)

def floorPoint (T t : Time) (k : ℕ) : Time :=
  (⌊t / mesh T k⌋₊ : Time) * mesh T k

theorem floorPoint_le {T : Time} (hT : 0 < T) (t : Time) (k : ℕ) :
    floorPoint T t k ≤ t := by
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le (bot_le : 0 ≤ t / mesh T k))
    (bot_le : 0 ≤ mesh T k)
  simpa only [div_mul_cancel₀ _ (mesh_pos hT k).ne', floorPoint] using h

theorem lt_floorPoint_add_mesh {T : Time} (hT : 0 < T) (t : Time) (k : ℕ) :
    t < floorPoint T t k + mesh T k := by
  have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / mesh T k)) (mesh_pos hT k)
  simpa only [div_mul_cancel₀ _ (mesh_pos hT k).ne', add_mul, one_mul, floorPoint] using h

theorem floorPoint_tendsto {T : Time} (hT : 0 < T) (t : Time) :
    Tendsto (floorPoint T t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hmesh := NNReal.tendsto_coe.mpr (mesh_tendsto_zero T)
  have hlow : Tendsto (fun k => (t : ℝ) - (mesh T k : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa only [NNReal.coe_zero, sub_zero] using tendsto_const_nhds.sub hmesh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro k
    have h := lt_floorPoint_add_mesh hT t k
    have h' : (t : ℝ) < (floorPoint T t k : ℝ) + (mesh T k : ℝ) := by exact_mod_cast h
    linarith
  · intro k
    exact_mod_cast floorPoint_le hT t k

theorem floor_le_steps {T t : Time} (hT : 0 < T) (ht : t ≤ T) (k : ℕ) :
    ⌊t / mesh T k⌋₊ ≤ 2 ^ k := by
  apply Nat.floor_le_of_le
  apply (div_le_iff₀ (mesh_pos hT k)).mpr
  have he : ((2 ^ k : ℕ) : Time) * mesh T k = T := by
    rw [mesh]
    exact mul_div_cancel₀ T (by positivity)
  rw [he]
  exact ht

/-- Closed sets retain membership at every time from the decreasing dyadic observations.
The initial state is an explicit premise because the finite grids omit time zero. -/
theorem mem_iInter_event_iff {E Ω : Type*} [TopologicalSpace E]
    (X : Time → Ω → E) {U : Set E} (hU : IsClosed U) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (h0 : X 0 ω ∈ U) :
    ω ∈ (⋂ k : ℕ, event X U T k) ↔ ∀ t : Time, t ≤ T → X t ω ∈ U := by
  constructor
  · intro h t ht
    by_cases hT : T = 0
    · have ht0 : t = 0 := le_antisymm (hT ▸ ht) bot_le
      simpa only [ht0] using h0
    · have hTpos : 0 < T := pos_iff_ne_zero.mpr hT
      apply hU.mem_of_tendsto (hc.continuousAt.tendsto.comp (floorPoint_tendsto hTpos t))
      apply Eventually.of_forall
      intro k
      let j := ⌊t / mesh T k⌋₊
      by_cases hj : j = 0
      · have hj' : ⌊t / mesh T k⌋₊ = 0 := hj
        simpa only [Function.comp_apply, floorPoint, hj', Nat.cast_zero, zero_mul] using h0
      · have H := (mem_event_iff X U T k ω).mp (mem_iInter.mp h k)
          (j - 1) (by have := floor_le_steps hTpos ht k; omega)
        have he : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
        simpa only [Function.comp_apply, he, floorPoint, j] using H
  · intro h
    apply mem_iInter.mpr
    intro k
    rw [mem_event_iff]
    intro j hj
    apply h
    calc
      ((j + 1 : ℕ) : Time) * mesh T k ≤ ((2 ^ k : ℕ) : Time) * mesh T k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) bot_le
      _ = T := by rw [mesh]; exact mul_div_cancel₀ T (by positivity)

theorem measurableSet_event {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (X : Time → Ω → E) (hX : ∀ t, Measurable (X t)) {U : Set E} (hU : MeasurableSet U)
    (T : Time) (k : ℕ) : MeasurableSet (event X U T k) := by
  have H (l : List Time) (r : Time) : MeasurableSet (GridKilling.survives X U r l) := by
    induction l generalizing r with
    | nil => exact MeasurableSet.univ
    | cons h l ih => exact (hX (r + h) hU).inter (ih (r + h))
  exact H (schedule T k) 0

/-- Continuity from above applies to the actual measurable grid events. -/
theorem tendsto_measure_event {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Time → Ω → E)
    (hX : ∀ t, Measurable (X t)) {U : Set E} (hU : MeasurableSet U) (T : Time) :
    Tendsto (fun k => μ (event X U T k)) atTop (𝓝 (μ (⋂ k : ℕ, event X U T k))) :=
  tendsto_measure_iInter_atTop (fun k => (measurableSet_event X hX hU T k).nullMeasurableSet)
    (antitone_event X U T) ⟨0, measure_ne_top μ _⟩

/-- Almost surely continuous paths with an initial state in U identify the
grid intersection with the literal all-times closed survival event. -/
theorem iInter_event_ae_eq {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Time → Ω → E) {U : Set E} (hU : IsClosed U) (T : Time)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (h0 : ∀ᵐ ω ∂μ, X 0 ω ∈ U) :
    (⋂ k : ℕ, event X U T k) =ᵐ[μ] {ω | ∀ t : Time, t ≤ T → X t ω ∈ U} := by
  filter_upwards [hc, h0] with ω hcω h0ω
  exact propext (mem_iInter_event_iff X hU T ω hcω h0ω)

theorem tendsto_measure_closed_survival {E Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Time → Ω → E)
    (hX : ∀ t, Measurable (X t)) {U : Set E} (hU : IsClosed U) (T : Time)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) (h0 : ∀ᵐ ω ∂μ, X 0 ω ∈ U) :
    Tendsto (fun k => μ (event X U T k)) atTop
      (𝓝 (μ {ω | ∀ t : Time, t ≤ T → X t ω ∈ U})) := by
  rw [← measure_congr (iInter_event_ae_eq μ X hU T hc h0)]
  exact tendsto_measure_event μ X hX hU.measurableSet T

end HuaPickrell.DyadicKilling
