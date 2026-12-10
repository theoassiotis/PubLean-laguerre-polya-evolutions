module

public import InterlacingDiffusions.Stochastic.ReflectedYWOpenIntervalData
public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixScalar
import Mathlib.Tactic

/-! Actual original-coefficient reflected prefixes on interior compacts of
 a finite physical open interval. No endpoint coefficient values are used. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem exists_reflected_yw_open_interval_clock_family {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (a c : ℝ) (Lb η : ℝ≥0) (hη : 0 < η)
    (hb : LipschitzOnWith Lb b (Ioo a c)) (hσ : ContinuousOn σ (Ioo a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Ioo a c, ∀ y ∈ Ioo a c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hgap : ∀ ω, l ω 0 < u ω 0)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hbufL : ∀ ω, a + 2*(η : ℝ) ≤ l ω 0) (hbufU : ∀ ω, u ω 0 ≤ c - 2*(η : ℝ)) :
    ∃ D : ℕ → Ω → Reflection.GlobalData,
      ∃ S : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (openIntervalWallClock l u a c η n),
      (∀ n ω, additiveReflectedPath (D n) 0 ω = ξ ω) ∧
      (∀ n ω t, t ≤ openIntervalWallClock l u a c η n ω →
        (D n ω).lower t = l ω t ∧ (D n ω).upper t = u ω t) ∧
      (∀ n, (S n).path = additiveReflectedPath (D n) ∧
        (S n).lowerPush = additiveReflectedLower (D n) ∧
        (S n).upperPush = additiveReflectedUpper (D n)) ∧
      (∀ n ω t, (S n).path t ω ∈ Ioo a c) := by
  let ll := fun n ω => Reflection.stoppedContinuous (l ω) (openIntervalWallClock l u a c η n ω)
  let uu := fun n ω => Reflection.stoppedContinuous (u ω) (openIntervalWallClock l u a c η n ω)
  let an := fun n => a + openIntervalWallBuffer η n
  let cn := fun n => c - openIntervalWallBuffer η n
  have hgeometry (n : ℕ) (ω : Ω) (t : ℝ≥0) :=
    openIntervalWallClock_prefix_bounds l u a c η hη hgap hbufL hbufU n ω (min t _) (min_le_right _ _)
  have hla (n : ℕ) : Adapted ℱ (fun t ω => ll n ω t) :=
    (openIntervalWallClock_stopped_adapted ℱ l u hl hu a c η n).1.adapted
  have hua (n : ℕ) : Adapted ℱ (fun t ω => uu n ω t) :=
    (openIntervalWallClock_stopped_adapted ℱ l u hl hu a c η n).2.adapted
  have hJ (n : ℕ) : Icc (an n) (cn n) ⊆ Ioo a c := by
    intro x hx
    have hδ := openIntervalWallBuffer_pos η hη n
    exact ⟨by dsimp only [an] at hx; linarith [hx.1], by dsimp only [cn] at hx; linarith [hx.2]⟩
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hac (n : ℕ) : an n ≤ cn n := by
    have h := hgeometry n ω₀ 0
    change l ω₀ (min 0 _) < u ω₀ (min 0 _) ∧ _ at h
    exact h.2.1.trans (h.1.le.trans h.2.2)
  have hinitL' (n : ℕ) : ∀ ω, ll n ω 0 ≤ ξ ω := by simpa [ll] using hinitL
  have hinitU' (n : ℕ) : ∀ ω, ξ ω ≤ uu n ω 0 := by simpa [uu] using hinitU
  choose D A hp hL hU hw hi hd using fun n =>
    exists_compact_reflected_prefix_equation hB ℱ hBa hind hnull b σ (an n) (cn n) (hac n) Lb
      (hb.mono (hJ n)) (hσ.mono (hJ n)) hρ K
      (fun x hx y hy hxy => hnoise x (hJ n hx) y (hJ n hy) hxy) ξ hξa
      (ll n) (uu n) (hla n) (hua n) (n+1)
      (fun ω t _ => (hgeometry n ω t).1) (hinitL' n) (hinitU' n)
      (fun ω t _ => (hgeometry n ω t).2)
  let S := fun n => (A n).restrictPrefix (openIntervalWallClock l u a c η n)
    (Eventually.of_forall fun ω => openIntervalWallClock_le l u a c η n ω) l u
    (Eventually.of_forall fun ω t ht => congrArg (fun s => l ω s) (min_eq_left ht))
    (Eventually.of_forall fun ω t ht => congrArg (fun s => u ω s) (min_eq_left ht))
  refine ⟨D, S, ?_, ?_, fun n => ⟨hp n, hL n, hU n⟩, fun n ω t => hJ n (hd n ω t)⟩
  · intro n ω
    rw [← hp n]
    exact hi n ω
  · intro n ω t ht
    have htT : t ≤ (n+1 : ℝ≥0) := ht.trans (openIntervalWallClock_le l u a c η n ω)
    constructor
    · rw [(hw n ω).1]
      change l ω (min (min t (n+1)) (openIntervalWallClock l u a c η n ω)) = l ω t
      rw [min_eq_left htT, min_eq_left ht]
    · rw [(hw n ω).2]
      change u ω (min (min t (n+1)) (openIntervalWallClock l u a c η n ω)) = u ω t
      rw [min_eq_left htT, min_eq_left ht]

end InterlacingDiffusions.Stochastic
