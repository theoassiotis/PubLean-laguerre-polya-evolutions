module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
import Mathlib.Tactic

/-! General-modulus uniqueness for actual finite-prefix stochastic equations.
The equation need not hold after the cutoff. -/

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
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

/-- A positive constant sensor has no raw exit before its cap. -/
theorem yw_closed_exit_const_one (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) T ω = T := by
  unfold boundedClosedExitTime
  have he : {s : ℝ≥0 | s ≤ T ∧ (1 : ℝ) ≤ 0} = ∅ := by
    ext s
    norm_num
  rw [he, empty_union, csInf_singleton]

/-- Reindex a genuine cutoff by an equal actual raw closed-exit clock. -/
theorem ReflectedPrefixEquation.pathwise_unique_of_cutoff_eq
    {cutoff : Ω → ℝ≥0}
    (S R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper cutoff)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hcut : cutoff = boundedClosedExitTime q T)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω = R.path t ω := by
  subst cutoff
  exact S.pathwise_unique R hqa hqc F hSD hRD L hb h0

/-- General-modulus uniqueness for actual stochastic equations holding only
on a finite prefix. All auxiliary continuation is constructed in the proof. -/
theorem ReflectedPrefixEquation.finite_prefix_pathwise_unique_of_modulus
    {T : ℝ≥0}
    (S R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper (fun _ => T))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ T → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T → S.path t ω = R.path t ω := by
  exact S.pathwise_unique_of_cutoff_eq R (fun _ _ => 1) T
    (funext fun ω => (yw_closed_exit_const_one T ω).symm)
    (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const)
    (hρ.testFamilyOn σ D₀ c hnoise) hSD hRD L hb h0

end InterlacingDiffusions.Stochastic
