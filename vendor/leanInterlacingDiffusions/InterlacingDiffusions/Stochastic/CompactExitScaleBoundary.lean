module

public import InterlacingDiffusions.Stochastic.CompactExitScaleBoundaryData
import Mathlib.Tactic

/-! Infinite scale excludes actual finite interior lifetime before a fixed
opposite interior level. All compact cutoff clocks and traces are supplied
by same-Brownian actual source solutions, not assumed event inclusions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

section Events
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}

/-- Finite physical interior lifetime before the path reaches the fixed
opposite upper interior level. -/
def ScalarInteriorFamily.finiteLifetimeBeforeUpper
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E) (u : ℝ) : Set Ω :=
  {ω | ∃ L : ℝ≥0, G.lifetime ω = (L : WithTop ℝ≥0) ∧ ∀ t : ℝ≥0, t < L → G.path t ω < u}

/-- Finite physical interior lifetime before the path reaches the fixed
opposite lower interior level. -/
def ScalarInteriorFamily.finiteLifetimeBeforeLower
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E) (l : ℝ) : Set Ω :=
  {ω | ∃ L : ℝ≥0, G.lifetime ω = (L : WithTop ℝ≥0) ∧ ∀ t : ℝ≥0, t < L → l < G.path t ω}

/-- Genuine actual compact-clock trace forces every finite-lifetime event
below the opposite level into each actual lower compact hitting event. -/
theorem finiteLifetimeBeforeUpper_ae_subset_lower_hit
    (R : ScalarDiffusionRegularOn a b I)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    {l u : ℝ} (hlx : l < x) (hxu : x < u) (hlI : l ∈ I) (huI : u ∈ I)
    (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    G.finiteLifetimeBeforeUpper u ≤ᵐ[P] {ω | F.exitLocation ω = l} := by
  filter_upwards [compact_exit_trace_before_interior_lifetime R hlx hxu (R.ordConnected.out hlI huI) G F,
    F.exitLocation_endpoints R hlx hxu hc hk hlI huI] with ω htrace hend hω
  obtain ⟨L,hL,hbelow⟩ := hω
  have htL : F.exitNNReal ω < L := WithTop.coe_lt_coe.mp (by simpa only [hL] using htrace.1)
  have hpath := htrace.2 (F.exitNNReal ω) le_rfl
  change F.exitLocation ω = G.path (F.exitNNReal ω) ω at hpath
  rcases hend with hleft | hright
  · exact hleft
  · have hh := hbelow _ htL
    rw [← hpath,hright] at hh
    exact False.elim ((lt_irrefl u) hh)

/-- Symmetric genuine-clock event inclusion at the upper physical end. -/
theorem finiteLifetimeBeforeLower_ae_subset_upper_hit
    (R : ScalarDiffusionRegularOn a b I)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    {l u : ℝ} (hlx : l < x) (hxu : x < u) (hlI : l ∈ I) (huI : u ∈ I)
    (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    G.finiteLifetimeBeforeLower l ≤ᵐ[P] {ω | F.exitLocation ω = u} := by
  filter_upwards [compact_exit_trace_before_interior_lifetime R hlx hxu (R.ordConnected.out hlI huI) G F,
    F.exitLocation_endpoints R hlx hxu hc hk hlI huI] with ω htrace hend hω
  obtain ⟨L,hL,habove⟩ := hω
  have htL : F.exitNNReal ω < L := WithTop.coe_lt_coe.mp (by simpa only [hL] using htrace.1)
  have hpath := htrace.2 (F.exitNNReal ω) le_rfl
  change F.exitLocation ω = G.path (F.exitNNReal ω) ω at hpath
  rcases hend with hleft | hright
  · have hh := habove _ htL
    rw [← hpath,hleft] at hh
    exact False.elim ((lt_irrefl l) hh)
  · exact hright

/-- The actual probability of finite lifetime before a fixed opposite upper
level vanishes when the lower exhaustion has infinite negative scale. -/
theorem finiteLifetimeBeforeUpper_measure_zero_of_scale_atBot
    (R : ScalarDiffusionRegularOn a b I)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (u : ℝ) (hxu : x < u) (huI : u ∈ I)
    (F : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (E.lower n) u x)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot) :
    P (G.finiteLifetimeBeforeUpper u) = 0 := by
  have hlI (n) : E.lower n ∈ I := E.inside n ⟨le_rfl,((E.lower_initial n).trans (E.upper_initial n)).le⟩
  exact measure_eq_zero_of_ae_subset_probability_tendsto_zero _ _
    (fun n => finiteLifetimeBeforeUpper_ae_subset_lower_hit R G (E.lower_initial n) hxu
      (hlI n) huI (F n) hc hk)
    (lower_compact_exit_probability_tendsto_zero R E.lower u x E.lower_initial hxu hlI huI F hc hk hscale)

/-- The actual symmetric upper infinite-scale probability exclusion. -/
theorem finiteLifetimeBeforeLower_measure_zero_of_scale_atTop
    (R : ScalarDiffusionRegularOn a b I)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (l : ℝ) (hlx : l < x) (hlI : l ∈ I)
    (F : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l (E.upper n) x)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.upper n)) atTop atTop) :
    P (G.finiteLifetimeBeforeLower l) = 0 := by
  have huI (n) : E.upper n ∈ I := E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩
  exact measure_eq_zero_of_ae_subset_probability_tendsto_zero _ _
    (fun n => finiteLifetimeBeforeLower_ae_subset_upper_hit R G hlx (E.upper_initial n)
      hlI (huI n) (F n) hc hk)
    (upper_compact_exit_probability_tendsto_zero R l E.upper x hlx E.upper_initial hlI huI F hc hk hscale)

/-- The exact source constructors discharge the entire compact family used
in the lower infinite-scale physical-arrival exclusion. -/
theorem finiteLifetimeBeforeUpper_measure_zero_of_regular
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (u : ℝ) (hxu : x < u) (huI : u ∈ I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot) :
    P (G.finiteLifetimeBeforeUpper u) = 0 := by
  have hlI (n) : E.lower n ∈ I := E.inside n ⟨le_rfl,((E.lower_initial n).trans (E.upper_initial n)).le⟩
  obtain ⟨F⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull R
    E.lower (fun _ => u) x E.lower_initial (fun _ => hxu) hlI (fun _ => huI)
  exact finiteLifetimeBeforeUpper_measure_zero_of_scale_atBot R G u hxu huI F hc hk hscale

/-- The exact source constructors also discharge the symmetric upper case. -/
theorem finiteLifetimeBeforeLower_measure_zero_of_regular
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (l : ℝ) (hlx : l < x) (hlI : l ∈ I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.upper n)) atTop atTop) :
    P (G.finiteLifetimeBeforeLower l) = 0 := by
  have huI (n) : E.upper n ∈ I := E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩
  obtain ⟨F⟩ := exists_scalar_compact_interval_families_of_regular hB ℱ hBa hind hnull R
    (fun _ => l) E.upper x (fun _ => hlx) E.upper_initial (fun _ => hlI) huI
  exact finiteLifetimeBeforeLower_measure_zero_of_scale_atTop R G l hlx hlI F hc hk hscale
end Events
end InterlacingDiffusions.Stochastic
