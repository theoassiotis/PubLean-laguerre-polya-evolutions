module

public import InterlacingDiffusions.Stochastic.OneWallClockExhaustion
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatchRegularity
import Mathlib.Tactic

/-! Literal adapted limsup patching with actual eventual clock coverage.
The approximation clocks need not be monotone on any sample. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- Pairwise prefix consistency and common-event eventual clock coverage
identify the literal limsup patch with every actual prefix simultaneously.
No clock monotonicity or supplied path limit is assumed. -/
theorem ywLifetimePatch_prefix_agreement_of_eventual_coverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0)
    (hcover : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ m : ℕ in atTop, T < τ m ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (τ n ω) (τ m ω) → X n t ω = X m t ω) :
    ∀ᵐ ω ∂P, ∀ n t, t ≤ τ n ω → X n t ω = ywLifetimePatch X t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ n m, ∀ t,
      t ≤ min (τ n ω) (τ m ω) → X n t ω = X m t ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hcons n)
  filter_upwards [hall, hcover] with ω hc hcov n t ht
  have hevent : ∀ᶠ m : ℕ in atTop, X m t ω = X n t ω := by
    filter_upwards [hcov t] with m hm
    exact (hc n m t (le_min ht hm.le)).symm
  change X n t ω = limsup (fun m => X m t ω) atTop
  rw [limsup_congr hevent, limsup_const]

/-- The signed-net representation of the upper push is locally the actual
upper prefix, under eventual rather than monotone clock coverage. -/
theorem ywLifetimePatchedUpper_prefix_agreement_of_eventual_coverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0)
    (hcover : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ m : ℕ in atTop, T < τ m ω)
    (L U : ℕ → ℝ≥0 → Ω → ℝ)
    (hL : ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (τ n ω) (τ m ω) → L n t ω = L m t ω)
    (hU : ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (τ n ω) (τ m ω) → U n t ω = U m t ω) :
    ∀ᵐ ω ∂P, ∀ n t, t ≤ τ n ω → U n t ω = ywLifetimePatchedUpper L U t ω := by
  have hN : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) →
      L n t ω - U n t ω = L m t ω - U m t ω := by
    intro n m
    filter_upwards [hL n m, hU n m] with ω hl hu t ht
    rw [hl t ht, hu t ht]
  filter_upwards [ywLifetimePatch_prefix_agreement_of_eventual_coverage P τ hcover L hL,
    ywLifetimePatch_prefix_agreement_of_eventual_coverage P τ hcover
      (fun n t ω => L n t ω - U n t ω) hN] with ω hl hn n t ht
  change U n t ω = ywLifetimePatch L t ω -
    ywLifetimePatch (fun n s α => L n s α - U n s α) t ω
  rw [← hl n t ht, ← hn n t ht]
  ring

/-- Local identification and eventual clock coverage give an actual globally
continuous patched path on one event. The exceptional samples are unrestricted. -/
theorem ywLifetimePatch_continuous_of_eventual_coverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0)
    (hcover : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ m : ℕ in atTop, T < τ m ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (τ n ω) (τ m ω) → X n t ω = X m t ω)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => ywLifetimePatch X t ω) := by
  filter_upwards [hcover, ae_all_iff.mpr hc,
    ywLifetimePatch_prefix_agreement_of_eventual_coverage P τ hcover X hcons]
    with ω hcov hcont hp
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n, hn⟩ := (hcov t).exists
  apply (hcont n).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact (hp n s hs.le).symm

/-- Increasing actual prefix pushes produce a globally increasing patched
push on the same eventual-coverage event. -/
theorem ywLifetimePatch_monotone_of_eventual_coverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0)
    (hcover : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ m : ℕ in atTop, T < τ m ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (τ n ω) (τ m ω) → X n t ω = X m t ω)
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun t => X n t ω)) :
    ∀ᵐ ω ∂P, Monotone (fun t => ywLifetimePatch X t ω) := by
  filter_upwards [hcover, ae_all_iff.mpr hm,
    ywLifetimePatch_prefix_agreement_of_eventual_coverage P τ hcover X hcons]
    with ω hcov hmono hp s t hst
  obtain ⟨n, hn⟩ := (hcov t).exists
  change ywLifetimePatch X s ω ≤ ywLifetimePatch X t ω
  rw [← hp n s (hst.trans hn.le), ← hp n t hn.le]
  exact hmono n hst

end InterlacingDiffusions.Stochastic
