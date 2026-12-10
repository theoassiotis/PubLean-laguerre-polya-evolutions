module

public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeExistence
import Mathlib.Tactic

/-! Constructed lifetime witnesses with separately adapted actual pushes.
Actual finite-prefix solutions retain their globally stopped walls. The literal
limsup patch gives a chosen measurable extension, with classical regulator
properties asserted only strictly before wall touch. No arbitrary lifetime
carrier is inferred to have adapted post-touch push extensions. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual clock-prefix construction retaining the complete frozen-wall
metadata and separate adaptation of both actual regulator processes. -/
theorem exists_reflected_yw_clock_family_with_adapted_regulators {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∃ D : ℕ → Ω → Reflection.GlobalData,
      ∃ S : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (ywLifetimeClock l u M n),
      (∀ n ω, additiveReflectedPath (D n) 0 ω = ξ ω) ∧
      (∀ n ω t, t ≤ ywLifetimeClock l u M n ω →
        (D n ω).lower t = l ω t ∧ (D n ω).upper t = u ω t) ∧
      (∀ n, (S n).path = additiveReflectedPath (D n) ∧
        (S n).lowerPush = additiveReflectedLower (D n) ∧
        (S n).upperPush = additiveReflectedUpper (D n)) ∧
      (∀ n ω, (D n ω).lower = Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) ∧
        (D n ω).upper = Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω)) ∧
      ∀ n, StronglyAdapted ℱ (fun t ω => additiveReflectedLower (D n) ω t) ∧
        StronglyAdapted ℱ (fun t ω => additiveReflectedUpper (D n) ω t) := by
  let ll := fun n ω => Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω)
  let uu := fun n ω => Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω)
  let C : ℕ → ℝ≥0 := fun n => M + n + 1
  have hgeometry (n : ℕ) := ywLifetimeClock_stopped_geometry l u M hgap hinitBound n
  have hla (n : ℕ) : Adapted ℱ (fun t ω => ll n ω t) :=
    (ywLifetimeClock_stopped_adapted ℱ l u hl hu M n).1.adapted
  have hua (n : ℕ) : Adapted ℱ (fun t ω => uu n ω t) :=
    (ywLifetimeClock_stopped_adapted ℱ l u hl hu M n).2.adapted
  have hdom (n : ℕ) (ω : Ω) (t : ℝ≥0) : -(C n : ℝ) ≤ ll n ω t ∧ uu n ω t ≤ (C n : ℝ) := by
    have h := (hgeometry n).2 ω t
    change ‖ll n ω t‖ + ‖uu n ω t‖ ≤ (M : ℝ) + n + 1 at h
    have hl0 := neg_abs_le (ll n ω t)
    have hu0 := le_abs_self (uu n ω t)
    simp only [Real.norm_eq_abs] at h
    change -((M : ℝ) + n + 1) ≤ ll n ω t ∧ uu n ω t ≤ (M : ℝ) + n + 1
    constructor <;> linarith [abs_nonneg (ll n ω t), abs_nonneg (uu n ω t)]
  have hinitL' (n : ℕ) : ∀ ω, ll n ω 0 ≤ ξ ω := by simpa [ll] using hinitL
  have hinitU' (n : ℕ) : ∀ ω, ξ ω ≤ uu n ω 0 := by simpa [uu] using hinitU
  choose D A hpath hlower hupper hwall hinit hdom using fun n =>
    exists_compact_reflected_prefix_equation hB ℱ hBa hind hnull b σ
      (-(C n : ℝ)) (C n : ℝ) (by linarith [(C n).coe_nonneg])
      Lb hb.lipschitzOnWith hσ.continuousOn hρ K
      (fun x _ y _ hxy => hnoise x y hxy) ξ hξa
      (ll n) (uu n) (hla n) (hua n) (n+1)
      (fun ω t _ => (hgeometry n).1 ω t) (hinitL' n) (hinitU' n)
      (fun ω t _ => hdom n ω t)
  let S := fun n => (A n).restrictPrefix (ywLifetimeClock l u M n)
    (Eventually.of_forall fun ω => ywLifetimeClock_le l u M n ω) l u
    (Eventually.of_forall fun ω t ht => congrArg (fun s => l ω s) (min_eq_left ht))
    (Eventually.of_forall fun ω t ht => congrArg (fun s => u ω s) (min_eq_left ht))
  have hfull (n ω) :
      (D n ω).lower = Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) ∧
      (D n ω).upper = Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω) := by
    constructor
    · rw [(hwall n ω).1]
      ext t
      change l ω (min (min t (n+1)) (ywLifetimeClock l u M n ω)) =
        l ω (min t (ywLifetimeClock l u M n ω))
      rw [min_assoc, min_eq_right (ywLifetimeClock_le l u M n ω)]
    · rw [(hwall n ω).2]
      ext t
      change u ω (min (min t (n+1)) (ywLifetimeClock l u M n ω)) =
        u ω (min t (ywLifetimeClock l u M n ω))
      rw [min_assoc, min_eq_right (ywLifetimeClock_le l u M n ω)]
  refine ⟨D, S, ?_, ?_, ?_, hfull, ?_⟩
  · intro n ω
    rw [← hpath n]
    exact hinit n ω
  · intro n ω t ht
    constructor
    · rw [(hfull n ω).1]
      exact congrArg (fun s => l ω s) (min_eq_left ht)
    · rw [(hfull n ω).2]
      exact congrArg (fun s => u ω s) (min_eq_left ht)
  · intro n
    exact ⟨hpath n, hlower n, hupper n⟩
  · intro n
    have hXa : StronglyAdapted ℱ (additiveReflectedPath (D n)) := by
      rw [← hpath n]
      exact (A n).adapted
    have hNa : StronglyAdapted ℱ (fun t ω =>
        additiveReflectedLower (D n) ω t - additiveReflectedUpper (D n) ω t) := by
      rw [← hlower n, ← hupper n]
      exact (A n).regulator_adapted
    exact stronglyAdapted_frozen_reflectedData_regulators ℱ (ll n) (uu n) (n+1)
      (D n) (hwall n) (hla n) (hua n) hXa hNa

/-- A constructed lifetime witness with separately adapted chosen lower and
upper processes. Their classical regulator properties concern only prefixes
strictly before wall touch; no arbitrary post-touch extension is inferred. -/
theorem exists_reflected_yw_wall_lifetime_with_adapted_regulators {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∃ S : ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b M ξ l u,
      StronglyAdapted ℱ S.lowerPush ∧ StronglyAdapted ℱ S.upperPush := by
  obtain ⟨D, S, hinit, hwall, hproj, hfull, hReg⟩ := exists_reflected_yw_clock_family_with_adapted_regulators hB ℱ hBa hind hnull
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
    upper_agreement := ?_ }, ?_, ?_⟩
  · intro n
    simpa only [(hproj n).1] using hXp n
  · intro n
    simpa only [(hproj n).2.1] using hLp n
  · intro n
    simpa only [(hproj n).2.2] using hUp n
  · exact ywLifetimePatch_stronglyAdapted ℱ L (fun n => (hReg n).1)
  · exact (ywLifetimePatch_stronglyAdapted ℱ L (fun n => (hReg n).1)).sub
      (ywLifetimePatch_stronglyAdapted ℱ (fun n t ω => L n t ω - U n t ω) hNa)

end InterlacingDiffusions.Stochastic
