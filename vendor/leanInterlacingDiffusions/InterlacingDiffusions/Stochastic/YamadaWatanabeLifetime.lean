module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
import Mathlib.Tactic

/-! True first-wall-collapse lifetime and actual prefix-only reflected SDE
data. The finite gap-cutoff clocks below will be proved to exhaust every
strictly pre-collapse time; no global original-coefficient SDER is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The true first time the common walls cease to be strictly ordered,
with top when the set is empty. -/
def reflectedWallCollapse {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | u ω t ≤ l ω t})

/-- Literal positive-gap sensor with gap threshold 1/(n+1). -/
def reflectedWallGapSensor {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => u ω t - l ω t - 1 / (n+1 : ℝ)

/-- A bounded true closed-exit prefix, with horizon n+1. -/
def reflectedWallPrefix {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (n : ℕ) : Ω → ℝ≥0 :=
  boundedClosedExitTime (reflectedWallGapSensor l u n) (n+1 : ℝ≥0)

/-- Actual reflected solutions on their pre-wall-collapse lifetime. Each
bounded gap prefix carries an actual prefix-only stochastic equation and
actual regulators. The raw path need not satisfy a global SDER.
No stochastic estimate or clock-exhaustion conclusion is stored as a field. -/
structure ReflectedWallLifetimeSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (D₀ : Set ℝ) (l u : Ω → C(ℝ≥0, ℝ)) where
  path : ℝ≥0 → Ω → ℝ
  prefix_data : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (reflectedWallPrefix l u n)
  prefix_agreement : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ reflectedWallPrefix l u n ω →
    (prefix_data n).path t ω = path t ω
  prefix_domain : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ reflectedWallPrefix l u n ω →
    (prefix_data n).path t ω ∈ D₀



/-- Every time strictly before first collapse has strictly ordered walls. -/
theorem reflectedWallCollapse_before {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (ω : Ω)
    (t s : ℝ≥0) (ht : (t : WithTop ℝ≥0) < reflectedWallCollapse l u ω) (hs : s ≤ t) :
    l ω s < u ω s := by
  by_contra! h
  have he : reflectedWallCollapse l u ω ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s, h, rfl⟩
  exact (not_le_of_gt ht) (he.trans (WithTop.coe_le_coe.mpr hs))

/-- Actual continuous positive wall gaps on a compact prefix give one of the
literal finite gap clocks containing that entire prefix. Exhaustion is proved. -/
theorem reflectedWallPrefix_covers_before {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (ω : Ω)
    (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < reflectedWallCollapse l u ω) :
    ∃ n : ℕ, t ≤ reflectedWallPrefix l u n ω := by
  let g := fun s : ℝ≥0 => u ω s - l ω s
  have hgc : Continuous g := (u ω).continuous.sub (l ω).continuous
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
    ⟨0, bot_le, bot_le⟩ hgc.continuousOn
  have hpos : 0 < g s := sub_pos.mpr (reflectedWallCollapse_before l u ω t s ht hs.2)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  let N := max n ⌈(t : ℝ)⌉₊
  have hnN : n ≤ N := le_max_left _ _
  have htN : t ≤ (N+1 : ℝ≥0) := by
    have hc : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈(t : ℝ)⌉₊ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    exact_mod_cast (by linarith : (t : ℝ) ≤ (N : ℝ) + 1)
  have hscale : 1 / (N+1 : ℝ) ≤ 1 / (n+1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
  have hq (r : ℝ≥0) (hr : r ≤ t) : 0 < reflectedWallGapSensor l u N r ω := by
    have hgr := hmin ⟨bot_le, hr⟩
    change g s ≤ g r at hgr
    dsimp only [reflectedWallGapSensor, g] at *
    linarith
  refine ⟨N, ?_⟩
  apply le_csInf ⟨(N+1 : ℝ≥0), Or.inr (mem_singleton _)⟩
  intro r hr
  rcases hr with ⟨_hrN, hzero⟩ | hr
  · by_cases htr : t ≤ r
    · exact htr
    · exact False.elim (not_le_of_gt (hq r (le_of_lt (lt_of_not_ge htr))) hzero)
  · exact (mem_singleton_iff.mp hr) ▸ htN

/-- The actual gap sensors are adapted to the same joint input filtration. -/
theorem reflectedWallGapSensor_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t)) (n : ℕ) :
    StronglyAdapted ℱ (reflectedWallGapSensor l u n) :=
  fun t => ((hu t).stronglyMeasurable.sub (hl t).stronglyMeasurable).sub stronglyMeasurable_const

/-- Equality-time form of the first barrier collision used by the source. -/
def reflectedWallTouch {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | l ω t = u ω t})

/-- For continuous initially ordered walls, first loss of strict order is
exactly the first equality time; crossing cannot occur before touching. -/
theorem reflectedWallCollapse_eq_touch {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (ω : Ω)
    (h0 : l ω 0 ≤ u ω 0) : reflectedWallCollapse l u ω = reflectedWallTouch l u ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    exact sInf_le ⟨s, hs.ge, rfl⟩
  · apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    let g := fun t : ℝ≥0 => u ω t - l ω t
    have hc : Continuous g := (u ω).continuous.sub (l ω).continuous
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' (show (0 : ℝ≥0) ≤ s from bot_le) hc.continuousOn
      (show (0 : ℝ) ∈ Icc (g s) (g 0) from ⟨sub_nonpos.mpr hs, sub_nonneg.mpr h0⟩)
    have he : l ω r = u ω r := (sub_eq_zero.mp hgr).symm
    have htouch : reflectedWallTouch l u ω ≤ (r : WithTop ℝ≥0) := sInf_le ⟨r, he, rfl⟩
    exact htouch.trans (WithTop.coe_le_coe.mpr hr.2)



variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {D₀ : Set ℝ} {l u : Ω → C(ℝ≥0, ℝ)}

/-- Actual local stochastic equations with the same Brownian driver, walls
and initial state have equal paths before the true first wall collapse.
The canonical bounded gap clocks are proved to exhaust that lifetime. -/
theorem reflected_wall_lifetime_pathwise_unique
    (S R : ReflectedWallLifetimeSolution P B hB ℱ hBa hind σ b D₀ l u)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (F : YWTestFamilyOn σ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < reflectedWallCollapse l u ω →
      S.path t ω = R.path t ω := by
  have hp (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ reflectedWallPrefix l u n ω →
      (S.prefix_data n).path t ω = (R.prefix_data n).path t ω := by
    have hz : (S.prefix_data n).path 0 =ᵐ[P] (R.prefix_data n).path 0 := by
      filter_upwards [S.prefix_agreement n, R.prefix_agreement n, h0] with ω hs hr hz
      exact (hs 0 bot_le).trans (hz.trans (hr 0 bot_le).symm)
    exact (S.prefix_data n).pathwise_unique (R.prefix_data n)
      (reflectedWallGapSensor_adapted ℱ l u hl hu n)
      (Eventually.of_forall fun ω => ((u ω).continuous.sub (l ω).continuous).sub continuous_const)
      F (S.prefix_domain n) (R.prefix_domain n) L hb hz
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr S.prefix_agreement,
    ae_all_iff.mpr R.prefix_agreement] with ω hpω hs hr t ht
  obtain ⟨n, hn⟩ := reflectedWallPrefix_covers_before l u ω t ht
  exact (hs n t hn).symm.trans ((hpω n t hn).trans (hr n t hn))

/-- General nondecreasing-modulus uniqueness before true wall collapse. The
analytic family, actual prefix continuations and clock exhaustion are all
produced by checked proofs; actual local equations are the input data. -/
theorem reflected_wall_lifetime_pathwise_unique_of_modulus
    (S R : ReflectedWallLifetimeSolution P B hB ℱ hBa hind σ b D₀ l u)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀)
    (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < reflectedWallCollapse l u ω →
      S.path t ω = R.path t ω :=
  reflected_wall_lifetime_pathwise_unique S R hl hu (hρ.testFamilyOn σ D₀ c hnoise) L hb h0

/-- The paper's equality-time lifetime form. Initial ordering is derived from
the actual local solution wall bounds, and the two collision clocks are
proved equal using continuity. -/
theorem reflected_wall_touch_pathwise_unique_of_modulus
    (S R : ReflectedWallLifetimeSolution P B hB ℱ hBa hind σ b D₀ l u)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < reflectedWallTouch l u ω →
      S.path t ω = R.path t ω := by
  have hp := reflected_wall_lifetime_pathwise_unique_of_modulus S R hl hu hρ c hnoise L hb h0
  filter_upwards [hp, (S.prefix_data 0).lower_bound, (S.prefix_data 0).upper_bound]
    with ω hpω hL hU t ht
  have hwall : l ω 0 ≤ u ω 0 := (hL 0 bot_le).trans (hU 0 bot_le)
  rw [← reflectedWallCollapse_eq_touch l u ω hwall] at ht
  exact hpω t ht

/-- Exact source diffusion normalization σ=√(2a), with the printed √a
modulus and explicit nonnegative a on the actual state domain, before the
paper's true first equality time of the common walls. -/
theorem reflected_sqrt_two_wall_touch_pathwise_unique {a ρ : ℝ → ℝ}
    (S R : ReflectedWallLifetimeSolution P B hB ℱ hBa hind (fun x => Real.sqrt (2*a x)) b D₀ l u)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (_ha : ∀ x ∈ D₀, 0 ≤ a x) (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < reflectedWallTouch l u ω →
      S.path t ω = R.path t ω :=
  reflected_wall_touch_pathwise_unique_of_modulus S R hl hu hρ 2 (sqrt_two_noise_bound hnoise) L hb h0

end InterlacingDiffusions.Stochastic
