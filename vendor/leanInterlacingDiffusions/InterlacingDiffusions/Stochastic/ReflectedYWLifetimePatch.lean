module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClocks
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-! Literal adapted patching of consistent reflected prefixes. The path and
signed regulator are real limsups. Individual pushes are identified locally
before the lifetime; no terminal value or continuity at wall touch is claimed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- Literal limsup patch. Its values outside all prefixes have no SDER claim. -/
def ywLifetimePatch {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => limsup (fun n => X n t ω) atTop

/-- Upper push chosen so that the actual global signed net is the measurable
limsup of the supplied signed nets. Its local values are proved below. -/
def ywLifetimePatchedUpper {Ω : Type*} (L U : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => ywLifetimePatch L t ω - ywLifetimePatch (fun n s α => L n s α - U n s α) t ω

theorem ywLifetimePatch_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n, StronglyAdapted ℱ (X n)) : StronglyAdapted ℱ (ywLifetimePatch X) := by
  intro t
  exact (Measurable.limsup (fun n => (hX n t).measurable)).stronglyMeasurable

theorem ywLifetimePatchedNet_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (L U : ℕ → ℝ≥0 → Ω → ℝ)
    (hnet : ∀ n, StronglyAdapted ℱ (fun t ω => L n t ω - U n t ω)) :
    StronglyAdapted ℱ (fun t ω => ywLifetimePatch L t ω - ywLifetimePatchedUpper L U t ω) := by
  have h := ywLifetimePatch_stronglyAdapted ℱ (fun n t ω => L n t ω - U n t ω) hnet
  convert h using 1
  funext t ω
  simp only [ywLifetimePatchedUpper, sub_sub_cancel]

/-- Pointwise common initial values are preserved on every sample. -/
theorem ywLifetimePatch_const_initial {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ)
    (h0 : ∀ n ω, X n 0 ω = ξ ω) : ∀ ω, ywLifetimePatch X 0 ω = ξ ω := by
  intro ω
  simp only [ywLifetimePatch, h0, limsup_const]

theorem ywLifetimePatchedUpper_const_initial {Ω : Type*} (L U : ℕ → ℝ≥0 → Ω → ℝ)
    (a b : Ω → ℝ) (hL : ∀ n ω, L n 0 ω = a ω) (hU : ∀ n ω, U n 0 ω = b ω) :
    ∀ ω, ywLifetimePatchedUpper L U 0 ω = b ω := by
  intro ω
  simp only [ywLifetimePatchedUpper, ywLifetimePatch, hL, hU, limsup_const, sub_sub_cancel]

/-- Actual monotone clocks and pairwise consistency make the literal patch
equal to every supplied prefix on one event containing all of its times. -/
theorem ywLifetimePatch_prefix_agreement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0) (hτ : ∀ ω, Monotone (fun n => τ n ω))
    (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → X n t ω = X m t ω) :
    ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω → X n t ω = ywLifetimePatch X t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ n m, ∀ t, t ≤ min (τ n ω) (τ m ω) → X n t ω = X m t ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hcons n)
  intro n
  filter_upwards [hall] with ω hc t ht
  have hevent : ∀ᶠ m : ℕ in atTop, X m t ω = X n t ω := by
    apply eventually_atTop.mpr
    refine ⟨n, fun m hm => ?_⟩
    exact (hc n m t (le_min ht (ht.trans (hτ ω hm)))).symm
  change X n t ω = limsup (fun m => X m t ω) atTop
  rw [limsup_congr hevent, limsup_const]

/-- The locally patched upper push is exactly the actual upper prefix.
No monotonicity or convergence of the global signed-net sequence is assumed. -/
theorem ywLifetimePatchedUpper_prefix_agreement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (τ : ℕ → Ω → ℝ≥0) (hτ : ∀ ω, Monotone (fun n => τ n ω))
    (L U : ℕ → ℝ≥0 → Ω → ℝ)
    (hL : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → L n t ω = L m t ω)
    (hU : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → U n t ω = U m t ω) :
    ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ τ n ω → U n t ω = ywLifetimePatchedUpper L U t ω := by
  have hN : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) →
      L n t ω - U n t ω = L m t ω - U m t ω := by
    intro n m
    filter_upwards [hL n m, hU n m] with ω hl hu t ht
    rw [hl t ht, hu t ht]
  intro n
  filter_upwards [ywLifetimePatch_prefix_agreement P τ hτ L hL n,
    ywLifetimePatch_prefix_agreement P τ hτ (fun n t ω => L n t ω - U n t ω) hN n]
    with ω hl hn t ht
  change U n t ω = ywLifetimePatch L t ω - ywLifetimePatch (fun n s α => L n s α - U n s α) t ω
  rw [← hl t ht, ← hn t ht]
  ring

end InterlacingDiffusions.Stochastic
