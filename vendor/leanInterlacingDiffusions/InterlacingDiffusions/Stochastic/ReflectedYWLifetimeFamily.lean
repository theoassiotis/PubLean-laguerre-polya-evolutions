module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeData
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePrefix
public import InterlacingDiffusions.Stochastic.ReflectedYWLocalCoefficients
import Mathlib.Tactic

/-! Genuinely construct bounded reflected stochastic prefixes on every
literal lifetime clock. No family consistency or exhaustion is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem exists_reflected_yw_clock_family {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
        (S n).upperPush = additiveReflectedUpper (D n)) := by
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
  choose D I hwall hXa hnet hinit hIa hIm hIc hI2 heq hraw using fun n =>
    exists_yw_reflected_on_compact_prefix hB ℱ hBa hind hnull b σ (-(C n : ℝ)) (C n : ℝ)
      (by linarith [(C n).coe_nonneg]) Lb hb.lipschitzOnWith hσ.continuousOn hρ K
      (fun x _ y _ hxy => hnoise x y hxy) ξ hξa (ll n) (uu n) (hla n) (hua n)
      (n+1) (fun ω t _ => (hgeometry n).1 ω t) (hinitL' n) (hinitU' n)
      (fun ω t _ => hdom n ω t)
  have hpathdom (n : ℕ) : ∀ ω t, additiveReflectedPath (D n) t ω ∈ Icc (-(C n : ℝ)) (C n : ℝ) :=
    reflectedPath_mem_Icc_of_stopped_walls (D n) (ll n) (uu n) (n+1) (-(C n : ℝ)) (C n : ℝ)
      (hwall n) (fun ω t _ => hdom n ω t)
  have hbound (n : ℕ) : ∃ Cσ : ℝ≥0, ∀ ω t, ‖σ (additiveReflectedPath (D n) t ω)‖ ≤ (Cσ : ℝ) := by
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
    exact ⟨Real.toNNReal A, fun ω t => (hA _ (hpathdom n ω t)).trans (Real.le_coe_toNNReal A)⟩
  choose Cσ hCσ using hbound
  have hrec (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ (n+1 : ℝ≥0) → additiveReflectedPath (D n) t ω -
      additiveReflectedPath (D n) 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (D n) r.toNNReal ω)) -
      (additiveReflectedLower (D n) ω t - additiveReflectedUpper (D n) ω t) = I n t ω := by
    filter_upwards [heq n] with ω h t ht
    rw [hinit n ω]
    linarith only [h t ht]
  let A := fun n => reflectedPrefixEquationOfBoundedNoiseData (hB := hB) b σ hb.continuous hσ
    (Cσ n) (ll n) (uu n) (n+1) (D n) (hCσ n) (hwall n) (hXa n) (hnet n) (I n) (hIc n) (hrec n) (hraw n)
  let S := fun n => (A n).restrictPrefix (ywLifetimeClock l u M n)
    (Eventually.of_forall fun ω => ywLifetimeClock_le l u M n ω) l u
    (Eventually.of_forall fun ω t ht => congrArg (fun s => l ω s) (min_eq_left ht))
    (Eventually.of_forall fun ω t ht => congrArg (fun s => u ω s) (min_eq_left ht))
  refine ⟨D, S, hinit, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
  intro n ω t ht
  have htT : t ≤ (n+1 : ℝ≥0) := ht.trans (ywLifetimeClock_le l u M n ω)
  constructor
  · rw [(hwall n ω).1]
    change l ω (min (min t (n+1)) (ywLifetimeClock l u M n ω)) = l ω t
    rw [min_eq_left htT, min_eq_left ht]
  · rw [(hwall n ω).2]
    change u ω (min (min t (n+1)) (ywLifetimeClock l u M n ω)) = u ω t
    rw [min_eq_left htT, min_eq_left ht]

end InterlacingDiffusions.Stochastic
