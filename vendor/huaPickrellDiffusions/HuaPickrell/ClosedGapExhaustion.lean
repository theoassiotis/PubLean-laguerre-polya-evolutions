module

public import HuaPickrell.KilledAlternating
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Positive closed gap margins exhaust continuous paths without collisions. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HuaPickrell.ClosedGapExhaustion

open LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type*}

/-- A closed set at a strictly positive distance from every collision hyperplane. -/
noncomputable def margin (n m : ℕ) : Set (Fin n → ℝ) :=
  {z | 1 / ((m : ℝ) + 1) ≤ jacobiGapSensor n 0 z}

theorem isClosed_margin (n m : ℕ) : IsClosed (margin n m) :=
  isClosed_le continuous_const (jacobiGapSensor_continuous n 0)

theorem monotone_margin (n : ℕ) : Monotone (margin n) := by
  intro i j hij z hz
  have h : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hij) le_rfl
  change 1 / ((j : ℝ) + 1) ≤ jacobiGapSensor n 0 z
  exact (one_div_le_one_div_of_le (by positivity) h).trans hz

def closedSurvival (Z : Time → Ω → Fin n → ℝ) (T : Time) (U : Set (Fin n → ℝ)) : Set Ω :=
  {ω | ∀ t : Time, t ≤ T → Z t ω ∈ U}

theorem monotone_closedSurvival (Z : Time → Ω → Fin n → ℝ) (T : Time) :
    Monotone (fun m => closedSurvival Z T (margin n m)) :=
  fun _ _ hij _ hω t ht => monotone_margin n hij (hω t ht)

theorem closedSurvival_subset_survival (Z : Time → Ω → Fin n → ℝ) (T : Time) (m : ℕ) :
    closedSurvival Z T (margin n m) ⊆ (KilledAlternating.collisionBy n Z T)ᶜ := by
  rintro ω hw ⟨t, ht, i, j, hij, htie⟩
  have hp : 0 < jacobiGapSensor n 0 (Z t ω) :=
    (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity).trans_le (hw t ht)
  have hg := (jacobiGapSensor_pos_iff n 0 (Z t ω)).mp hp i j hij
  rw [htie, sub_self, abs_zero] at hg
  exact lt_irrefl 0 hg

/-- On a continuous trajectory, surviving the closed interval implies a
uniform positive gap. The finite test function includes the case of no pairs. -/
theorem exists_margin_of_survival (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Z t ω))
    (hs : ω ∉ KilledAlternating.collisionBy n Z T) :
    ∃ m, ω ∈ closedSurvival Z T (margin n m) := by
  let F := fun t : Time => jacobiGapSensor n 0 (Z t ω)
  have hF : Continuous F := (jacobiGapSensor_continuous n 0).comp hc
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (bot_le : (0 : Time) ≤ T)) hF.continuousOn
  have hpos : 0 < F u := by
    apply (jacobiGapSensor_pos_iff n 0 (Z u ω)).mpr
    intro i j hij
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hs ⟨u, hu.2, i, j, hij, h⟩))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact ⟨m, fun t ht => hm.le.trans (hmin ⟨bot_le, ht⟩)⟩

theorem ae_survival_eq_iUnion {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Z : Time → Ω → Fin n → ℝ) (T : Time)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω)) :
    (KilledAlternating.collisionBy n Z T)ᶜ =ᵐ[μ]
      ⋃ m, closedSurvival Z T (margin n m) := by
  filter_upwards [hc] with ω hω
  exact propext ⟨fun h => Set.mem_iUnion.mpr (exists_margin_of_survival Z T ω hω h),
    fun h => by obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
                exact closedSurvival_subset_survival Z T m hm⟩

end HuaPickrell.ClosedGapExhaustion
