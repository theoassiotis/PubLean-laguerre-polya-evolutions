module

public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactConsistency
public import InterlacingDiffusions.Analysis.ScalarDiffusionRegularBoundedExistence
public import InterlacingDiffusions.Analysis.ScalarDiffusionExhaustion

/-! A constructed consistent family of actual scalar compact-exit diffusions
on an exhaustive sequence of interior intervals, with growing finite horizons.
All family consistency is proved from same-Brownian strong uniqueness. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The increasing deterministic horizons are finite and eventually cover
all finite observation times. -/
def scalarInteriorHorizon (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

theorem scalarInteriorHorizon_pos (n : ℕ) : 0 < scalarInteriorHorizon n := by
  unfold scalarInteriorHorizon
  positivity

theorem scalarInteriorHorizon_monotone : Monotone scalarInteriorHorizon := by
  intro m n h
  change (m : ℝ≥0)+1 ≤ (n : ℝ≥0)+1
  have hmn : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast h
  simpa only [add_comm] using add_le_add_right hmn (1 : ℝ≥0)

/-- Every finite time lies strictly below one of the constructed horizons. -/
theorem scalarInteriorHorizon_covers (t : ℝ≥0) : ∃ n, t < scalarInteriorHorizon n := by
  refine ⟨⌈t⌉₊, ?_⟩
  exact (Nat.le_ceil t).trans_lt (lt_add_of_pos_right _ (by norm_num))

/-- Actual same-basis prefix solutions and their proved nested consistency.
The global auxiliary noise caps are construction outputs, not hypotheses on
original coefficients outside the localized domain. -/
structure ScalarInteriorFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) {I : Set ℝ} {x : ℝ} (E : ScalarInteriorExhaustion I x) where
  prefix_data : ∀ n, ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b
    (E.lower n) (E.upper n) x (scalarInteriorHorizon n)
  noise_cap : ℕ → ℝ≥0
  noise_bound : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖(prefix_data n).noise t ω‖ ≤ (noise_cap n : ℝ)
  consistent : ∀ n m, n ≤ m → ∀ᵐ ω ∂P,
    scalarInteriorExit (prefix_data n).path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω ≤
      scalarInteriorExit (prefix_data m).path (E.lower m) (E.upper m) (scalarInteriorHorizon m) ω ∧
    ∀ t, t ≤ scalarInteriorExit (prefix_data n).path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω →
      (prefix_data n).path t ω = (prefix_data m).path t ω

/-- Construct the entire actual interior family under (R), including its
exhaustion and every larger auxiliary compact interval used in the producers. -/
theorem exists_scalar_interior_family_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) {x : ℝ} (hx : x ∈ I) :
    ∃ E : ScalarInteriorExhaustion I x, Nonempty (ScalarInteriorFamily P B hB ℱ hBa hind a b E) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hx
  have hex (n : ℕ) : ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun y => Real.sqrt (2*a y)) b (E.lower n) (E.upper n) x (scalarInteriorHorizon n),
      ∃ C : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ) := by
    obtain ⟨A, C, hAl, huC, hAC⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull R
      A (E.lower n) x (E.upper n) C hAl (E.lower_initial n) (E.upper_initial n) huC hAC
      (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n)
  choose S cap hcap using hex
  refine ⟨E, ⟨{ prefix_data := S, noise_cap := cap, noise_bound := hcap, consistent := ?_ }⟩⟩
  intro n m hnm
  exact ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    (E.lower_antitone hnm) (E.upper_initial n) (E.lower_initial n) (E.upper_monotone hnm)
    (E.inside m) (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos m)
    (scalarInteriorHorizon_monotone hnm) (S n) (S m) (cap n) (cap m) (hcap n) (hcap m)

end InterlacingDiffusions.Stochastic
