module

public import LaguerreEvolution.Internal.BoundedClosedExitTime
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Tactic

/-! Genuine original-filtration discrete stopping approximations to raw bounded
closed exits. The raw exit is not assumed to be an exact stopping time. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma natClock_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (k : ℕ) (J : Ω → ℕ)
    (hJ : ∀ j : ℕ, MeasurableSet[ℱ ((j : ℝ≥0) / ((k : ℝ≥0) + 1))] {ω | J ω ≤ j}) :
    IsStoppingTime ℱ (fun ω => (((J ω : ℝ≥0) / ((k : ℝ≥0) + 1)) : WithTop ℝ≥0)) := by
  intro s
  let q : ℝ≥0 := (k : ℝ≥0) + 1
  let j := Nat.floor (s * q)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hj : (j : ℝ≥0) / q ≤ s := (div_le_iff₀ hq).mpr (Nat.floor_le (by positivity))
  have he : {ω | (((J ω : ℝ≥0) / q) : WithTop ℝ≥0) ≤ s} = {ω | J ω ≤ j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
    exact (div_le_iff₀ hq).trans (Nat.le_floor_iff (by positivity)).symm
  change MeasurableSet[ℱ s] {ω | (((J ω : ℝ≥0) / q) : WithTop ℝ≥0) ≤ s}
  rw [he]
  exact ℱ.mono hj _ (hJ j)

open scoped Classical in
noncomputable def prefixGridExitTime {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  min (((hittingBtwn (fun (j : ℕ) => (closedPrefixEvent f ((j : ℝ≥0) / ((k : ℝ≥0) + 1))).indicator
      (fun _ => (1 : ℝ))) {1} 0 (Nat.ceil (((k : ℝ≥0) + 1) * T)) ω : ℕ) : ℝ≥0) /
    ((k : ℝ≥0) + 1)) T

lemma prefixGridExitTime_le {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (k : ℕ) (ω : Ω) : prefixGridExitTime f T k ω ≤ T := min_le_right _ _

lemma prefixGridExitTime_countable {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (k : ℕ) :
    (Set.range (fun ω => (prefixGridExitTime f T k ω : WithTop ℝ≥0))).Countable := by
  apply (Set.countable_range (fun j : ℕ =>
    ((min ((j : ℝ≥0) / ((k : ℝ≥0) + 1)) T : ℝ≥0) : WithTop ℝ≥0))).mono
  rintro x ⟨ω, rfl⟩
  exact ⟨_, rfl⟩

lemma prefixGridExitTime_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f)
    (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime ℱ (fun ω => (prefixGridExitTime f T k ω : WithTop ℝ≥0)) := by
  classical
  let q : ℝ≥0 := (k : ℝ≥0) + 1
  let N := Nat.ceil (q * T)
  let u := fun (j : ℕ) => (closedPrefixEvent f ((j : ℝ≥0) / q)).indicator (fun _ => (1 : ℝ))
  let H := hittingBtwn u {1} 0 N
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun j => ℱ ((j : ℝ≥0) / q),
      fun i j hij => ℱ.mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (show (0 : ℝ≥0) ≤ q from bot_le)),
      fun j => ℱ.le _⟩
  have hu : Adapted 𝒢 u := by
    intro j
    exact measurable_const.indicator (closedPrefixEvent_measurable ℱ f ha _)
  have hH : IsStoppingTime 𝒢 (fun ω => (H ω : WithTop ℕ)) :=
    hu.isStoppingTime_hittingBtwn (measurableSet_singleton (1 : ℝ))
  have hJ (j : ℕ) : MeasurableSet[ℱ ((j : ℝ≥0) / q)] {ω | H ω ≤ j} := by
    have hh := hH j
    change MeasurableSet[ℱ ((j : ℝ≥0) / q)]
      {ω | (H ω : WithTop ℕ) ≤ (j : WithTop ℕ)} at hh
    have he : {ω | (H ω : WithTop ℕ) ≤ (j : WithTop ℕ)} = {ω | H ω ≤ j} := by
      ext ω
      exact WithTop.coe_le_coe
    rw [he] at hh
    exact hh
  have hs := (natClock_isStoppingTime ℱ k H hJ).min_const T
  simpa only [prefixGridExitTime, q, N, u, H, WithTop.coe_min] using hs

lemma prefixGridExitTime_bounds {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (k : ℕ) (ω : Ω) (hc : Continuous (fun s => f s ω)) :
    boundedClosedExitTime f T ω ≤ prefixGridExitTime f T k ω ∧
      prefixGridExitTime f T k ω ≤ upwardTimeGrid k (boundedClosedExitTime f T ω) := by
  classical
  let q : ℝ≥0 := (k : ℝ≥0) + 1
  let N := Nat.ceil (q * T)
  let u := fun (j : ℕ) => (closedPrefixEvent f ((j : ℝ≥0) / q)).indicator (fun _ => (1 : ℝ))
  let H := hittingBtwn u {1} 0 N
  let ρ := boundedClosedExitTime f T ω
  have hq : 0 < q := by dsimp only [q]; positivity
  have hρ : ρ ≤ T := boundedClosedExitTime_le f T ω
  have hu (j) : u j ω ∈ ({1} : Set ℝ) ↔ ω ∈ closedPrefixEvent f ((j : ℝ≥0) / q) := by
    dsimp only [u]
    by_cases h : ω ∈ closedPrefixEvent f ((j : ℝ≥0) / q)
    · rw [indicator_of_mem h]
      exact ⟨fun _ => h, fun _ => mem_singleton 1⟩
    · rw [indicator_of_notMem h]
      simp only [mem_singleton_iff, zero_ne_one, h]
  have hNT : T ≤ (N : ℝ≥0) / q := by
    apply (le_div_iff₀ hq).mpr
    calc
      T * q = q * T := mul_comm _ _
      _ ≤ (N : ℝ≥0) := Nat.le_ceil (q * T)
  have hlower : ρ ≤ (H ω : ℝ≥0) / q := by
    by_contra! hlt
    have hHN : H ω < N := by
      by_contra! hn
      have he : H ω = N := le_antisymm (hittingBtwn_le ω) hn
      rw [he] at hlt
      exact (not_lt_of_ge (hρ.trans hNT)) hlt
    have hd := (hu (H ω)).mp (hittingBtwn_mem_set_of_hittingBtwn_lt hHN)
    obtain ⟨s, hs, hf⟩ := (closedPrefixEvent_iff f _ ω hc).mp hd
    exact (not_le_of_gt (boundedClosedExitTime_before f T ω s (hs.trans_lt hlt))) hf
  constructor
  · exact le_min hlower hρ
  · change min ((H ω : ℝ≥0) / q) T ≤ upwardTimeGrid k ρ
    by_cases hρT : ρ < T
    · let j := Nat.ceil (q * ρ)
      have hjN : j ≤ N := Nat.ceil_mono (mul_le_mul_of_nonneg_left hρ (show (0 : ℝ≥0) ≤ q from bot_le))
      have hjρ : ρ ≤ (j : ℝ≥0) / q := by
        apply (le_div_iff₀ hq).mpr
        calc
          ρ * q = q * ρ := mul_comm _ _
          _ ≤ (j : ℝ≥0) := Nat.le_ceil (q * ρ)
      have hd : ω ∈ closedPrefixEvent f ((j : ℝ≥0) / q) :=
        (closedPrefixEvent_iff f _ ω hc).mpr
          ⟨ρ, hjρ, boundedClosedExitTime_touch f T ω hc hρT⟩
      have hHj : H ω ≤ j := hittingBtwn_le_of_mem (Nat.zero_le j) hjN ((hu j).mpr hd)
      calc
        _ ≤ (H ω : ℝ≥0) / q := min_le_left _ _
        _ ≤ (j : ℝ≥0) / q := div_le_div_of_nonneg_right (Nat.cast_le.mpr hHj) (show (0 : ℝ≥0) ≤ q from bot_le)
        _ = _ := rfl
    · have he : ρ = T := le_antisymm hρ (le_of_not_gt hρT)
      rw [he]
      exact (min_le_right _ _).trans (upwardTimeGrid_bounds k T).1

lemma prefixGridExitTime_tendsto {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => f s ω)) :
    Tendsto (fun k => prefixGridExitTime f T k ω) atTop (𝓝 (boundedClosedExitTime f T ω)) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (upwardTimeGrid_tendsto _) (fun k => (prefixGridExitTime_bounds f T k ω hc).1)
    (fun k => (prefixGridExitTime_bounds f T k ω hc).2)

lemma continuous_martingale_closed_exit_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun s => f s ω))
    (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (hmc : ∀ᵐ ω ∂P, Continuous (fun s => M s ω)) (T : ℝ≥0) :
    Integrable (fun ω => M (boundedClosedExitTime f T ω) ω) P ∧
      Tendsto (fun k => eLpNorm
        ((fun ω => M (prefixGridExitTime f T k ω) ω) -
          (fun ω => M (boundedClosedExitTime f T ω) ω)) 1 P) atTop (𝓝 0) ∧
      (∫ ω, M (boundedClosedExitTime f T ω) ω ∂P) = ∫ ω, M 0 ω ∂P := by
  let τ := fun k ω => (prefixGridExitTime f T k ω : WithTop ℝ≥0)
  have ht : ∀ᵐ ω ∂P, Tendsto (fun k => (τ k ω).untopA) atTop
      (𝓝 (boundedClosedExitTime f T ω)) := by
    filter_upwards [hfc] with ω hω
    simpa only [τ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      prefixGridExitTime_tendsto f T ω hω
  obtain ⟨hi, hl, he⟩ := continuous_martingale_bounded_time_limit ℱ M hm hmc τ
    (fun k => prefixGridExitTime_isStoppingTime ℱ f ha T k) T
    (fun k ω => WithTop.coe_le_coe.mpr (prefixGridExitTime_le f T k ω))
    (fun k => prefixGridExitTime_countable f T k) (boundedClosedExitTime f T) ht
  have hfn (k) : stoppedValue M (τ k) = fun ω => M (prefixGridExitTime f T k ω) ω := by
    funext ω
    change M ((prefixGridExitTime f T k ω : WithTop ℝ≥0).untopA) ω = _
    simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  refine ⟨hi, ?_, ?_⟩
  · simpa only [hfn] using hl
  · exact he.trans (by
      calc
        _ = ∫ ω, P[M T | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
        _ = _ := integral_congr_ae (hm.condExp_ae_eq (bot_le : (0 : ℝ≥0) ≤ T)))

end LaguerreGeneral.Internal
