module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeFamily
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistencyFamily
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeRegularity
import Mathlib.Tactic

/-! Actual adapted two-finite-wall reflected stochastic existence strictly
before first wall touch. Bounded local solutions, their path and individual
regulator consistency, and the literal adapted patch are constructed. No
terminal individual regulator finiteness or post-touch equation is claimed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem exists_reflected_yw_wall_lifetime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb M : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hgap : ∀ ω, l ω 0 < u ω 0)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hinitBound : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (M : ℝ)) :
    Nonempty (ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b M ξ l u) := by
  obtain ⟨D, S, hinit, hwall, hproj⟩ := exists_reflected_yw_clock_family hB ℱ hBa hind hnull
    b σ Lb M hb hσ hρ K hnoise ξ hξa l u hl hu hgap hinitL hinitU hinitBound
  have hcons := reflected_yw_clock_family_consistent Lb M hb hρ K hnoise ξ l u hl hu D S hinit hwall hproj
  let X := fun n => additiveReflectedPath (D n)
  let L := fun n t ω => additiveReflectedLower (D n) ω t
  let U := fun n t ω => additiveReflectedUpper (D n) ω t
  have hXcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (ywLifetimeClock l u M n ω) (ywLifetimeClock l u M m ω) →
      X n t ω = X m t ω := fun n m => (hcons n m).mono fun _ h t ht => (h t ht).1
  have hLcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (ywLifetimeClock l u M n ω) (ywLifetimeClock l u M m ω) →
      L n t ω = L m t ω := fun n m => (hcons n m).mono fun _ h t ht => (h t ht).2.1
  have hUcons : ∀ n m, ∀ᵐ ω ∂P, ∀ t, t ≤ min (ywLifetimeClock l u M n ω) (ywLifetimeClock l u M m ω) →
      U n t ω = U m t ω := fun n m => (hcons n m).mono fun _ h t ht => (h t ht).2.2
  have hXa (n : ℕ) : StronglyAdapted ℱ (X n) := by
    change StronglyAdapted ℱ (additiveReflectedPath (D n))
    rw [← (hproj n).1]
    exact (S n).adapted
  have hNa (n : ℕ) : StronglyAdapted ℱ (fun t ω => L n t ω - U n t ω) := by
    simpa only [(hproj n).2.1, (hproj n).2.2] using (S n).regulator_adapted
  have hL0 (n : ℕ) (ω : Ω) : L n 0 ω = 0 := (Reflection.globalSolution (D n ω)).lower_zero
  have hU0 (n : ℕ) (ω : Ω) : U n 0 ω = 0 := (Reflection.globalSolution (D n ω)).upper_zero
  have hXp := ywLifetimePatch_prefix_agreement P (ywLifetimeClock l u M)
    (ywLifetimeClock_mono l u M) X hXcons
  have hLp := ywLifetimePatch_prefix_agreement P (ywLifetimeClock l u M)
    (ywLifetimeClock_mono l u M) L hLcons
  have hUp := ywLifetimePatchedUpper_prefix_agreement P (ywLifetimeClock l u M)
    (ywLifetimeClock_mono l u M) L U hLcons hUcons
  refine ⟨{
    path := ywLifetimePatch X
    lowerPush := ywLifetimePatch L
    upperPush := ywLifetimePatchedUpper L U
    adapted := ywLifetimePatch_stronglyAdapted ℱ X hXa
    net_adapted := ywLifetimePatchedNet_stronglyAdapted ℱ L U hNa
    initial := ywLifetimePatch_const_initial X ξ hinit
    lower_zero := ywLifetimePatch_const_initial L (fun _ => 0) hL0
    upper_zero := ywLifetimePatchedUpper_const_initial L U (fun _ => 0) (fun _ => 0) hL0 hU0
    prefix_data := S
    path_agreement := ?_
    lower_agreement := ?_
    upper_agreement := ?_ }⟩
  · intro n
    simpa only [(hproj n).1] using hXp n
  · intro n
    simpa only [(hproj n).2.1] using hLp n
  · intro n
    simpa only [(hproj n).2.2] using hUp n

end InterlacingDiffusions.Stochastic
