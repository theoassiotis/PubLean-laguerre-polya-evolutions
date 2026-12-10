module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClocks
import Mathlib.Tactic

/-! Direct actual-clock adapters for local existence, consistency and patching. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*}

/-- Every actual clock lies at or before the source first-touch lifetime. -/
theorem ywLifetimeClock_le_touch (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (hgap : ∀ ω, l ω 0 < u ω 0) (hinit : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (M : ℝ))
    (n : ℕ) (ω : Ω) :
    (ywLifetimeClock l u M n ω : WithTop ℝ≥0) ≤ reflectedWallTouch l u ω := by
  apply le_sInf
  rintro _ ⟨s, hs, rfl⟩
  by_contra! h
  have hsc : s ≤ ywLifetimeClock l u M n ω := (WithTop.coe_lt_coe.mp h).le
  have hstrict := (ywLifetimeClock_prefix_bounds l u M hgap hinit n ω s hsc).1
  exact (ne_of_lt hstrict) hs

/-- A strictly pre-lifetime time eventually lies strictly inside all later
clocks, allowing an actual local neighborhood in a patched solution. -/
theorem ywLifetimeClock_eventually_covers_before_touch (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (ω : Ω) (hgap : l ω 0 < u ω 0) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < reflectedWallTouch l u ω) :
    ∃ N : ℕ, ∀ n ≥ N, t < ywLifetimeClock l u M n ω := by
  obtain ⟨s, hts, hsτ⟩ := WithTop.lt_iff_exists_coe_btwn.mp ht
  obtain ⟨N, hN⟩ := ywLifetimeClock_covers_before_touch l u M ω hgap s hsτ
  refine ⟨N, fun n hn => ?_⟩
  exact (WithTop.coe_lt_coe.mp hts).trans_le (hN.trans (ywLifetimeClock_mono l u M ω hn))

/-- The actual stopped walls equal their original values throughout the
clock prefix, including its endpoint. -/
theorem ywLifetimeClock_stopped_wall_eq (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ ywLifetimeClock l u M n ω) :
    Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) t = l ω t ∧
      Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω) t = u ω t := by
  simp only [Reflection.stoppedContinuous_apply, min_eq_left ht, and_self]

/-- A later deterministic freeze does not change walls already frozen at a
smaller actual clock. This directly matches the bounded-prefix constructor. -/
theorem ywLifetimeClock_stopped_wall_idempotent (f : Ω → C(ℝ≥0, ℝ))
    (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) (ω : Ω) :
    Reflection.stoppedContinuous (Reflection.stoppedContinuous (f ω) (ywLifetimeClock l u M n ω))
      (n+1 : ℝ≥0) = Reflection.stoppedContinuous (f ω) (ywLifetimeClock l u M n ω) := by
  ext t
  simp only [Reflection.stoppedContinuous_apply, min_assoc,
    min_eq_right (ywLifetimeClock_le l u M n ω)]

end InterlacingDiffusions.Stochastic
