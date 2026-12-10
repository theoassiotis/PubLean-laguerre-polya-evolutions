module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
import Mathlib.Tactic

/-! Finite-prefix and exact source-normalization corollaries for one-wall
and unreflected equations. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {wall : Ω → C(ℝ≥0, ℝ)}

/-- Reindex the actual cutoff by an equal closed-exit clock. -/
theorem OneWallPrefixEquation.pathwise_unique_of_cutoff_eq
    {cutoff : Ω → ℝ≥0} (S R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall cutoff)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hcut : cutoff = boundedClosedExitTime q T)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω = R.path t ω := by
  subst cutoff
  exact S.pathwise_unique_of_modulus R hqa hqc hρ c hnoise hSD hRD L hb h0

/-- General-modulus uniqueness for an actual equation required only through
an arbitrary finite deterministic horizon. -/
theorem OneWallPrefixEquation.finite_prefix_pathwise_unique_of_modulus
    {T : ℝ≥0} (S R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall (fun _ => T))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω = R.path t ω :=
  S.pathwise_unique_of_cutoff_eq R (fun _ _ => 1) T
    (funext fun ω => (yw_closed_exit_const_one T ω).symm)
    (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const)
    hρ c hnoise hSD hRD L hb h0

/-- Exact printed √a modulus with the actual √(2a) SDE normalization.
No absent-wall adaptation or terminal regulator value is asserted. -/
theorem OneWallPrefixEquation.sqrt_two_prefix_pathwise_unique
    {a ρ : ℝ → ℝ} {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {D₀ : Set ℝ}
    (S R : OneWallPrefixEquation P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b isLower wall (boundedClosedExitTime q T))
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (_ha : ∀ x ∈ D₀, 0 ≤ a x) (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω = R.path t ω :=
  S.pathwise_unique_of_modulus R hqa hqc hρ 2 (sqrt_two_noise_bound hnoise) hSD hRD L hb h0

/-- Reindex the actual cutoff by an equal closed-exit clock. -/
theorem UnreflectedPrefixEquation.pathwise_unique_of_cutoff_eq
    {cutoff : Ω → ℝ≥0} (S R : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hcut : cutoff = boundedClosedExitTime q T)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω = R.path t ω := by
  subst cutoff
  exact S.pathwise_unique_of_modulus R hqa hqc hρ c hnoise hSD hRD L hb h0

/-- General-modulus uniqueness for an actual equation required only through
an arbitrary finite deterministic horizon. -/
theorem UnreflectedPrefixEquation.finite_prefix_pathwise_unique_of_modulus
    {T : ℝ≥0} (S R : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (fun _ => T))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω = R.path t ω :=
  S.pathwise_unique_of_cutoff_eq R (fun _ _ => 1) T
    (funext fun ω => (yw_closed_exit_const_one T ω).symm)
    (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const)
    hρ c hnoise hSD hRD L hb h0

/-- Exact printed √a modulus with the actual √(2a) SDE normalization.
No absent-wall adaptation or terminal regulator value is asserted. -/
theorem UnreflectedPrefixEquation.sqrt_two_prefix_pathwise_unique
    {a ρ : ℝ → ℝ} {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {D₀ : Set ℝ}
    (S R : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b (boundedClosedExitTime q T))
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (_ha : ∀ x ∈ D₀, 0 ≤ a x) (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω = R.path t ω :=
  S.pathwise_unique_of_modulus R hqa hqc hρ 2 (sqrt_two_noise_bound hnoise) hSD hRD L hb h0

end InterlacingDiffusions.Stochastic
