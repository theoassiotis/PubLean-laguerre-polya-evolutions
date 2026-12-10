module

public import InterlacingDiffusions.Stochastic.CompactExitScaleBoundaryTrace
import Mathlib.Tactic

/-! Actual compact hitting probabilities on one Brownian basis tend to zero
at an infinite-scale physical end. No finite-scale criterion is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Construct every actual compact process on the original common Brownian
basis. Source openness supplies all auxiliary outer margins. -/
theorem exists_scalar_compact_interval_families_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (l u : ℕ → ℝ) (x : ℝ) (hlx : ∀ n, l n < x) (hxu : ∀ n, x < u n)
    (hlI : ∀ n, l n ∈ I) (huI : ∀ n, u n ∈ I) :
    Nonempty (∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (l n) (u n) x) := by
  have hex (n) : Nonempty (ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (l n) (u n) x) := by
    obtain ⟨A,d,hAl,hld,hAI⟩ := scalar_open_interval_margin R.isOpen (hlI n)
    obtain ⟨e,C,heu,huC,hCI⟩ := scalar_open_interval_margin R.isOpen (huI n)
    have hA : A ∈ I := hAI ⟨le_rfl,(hAl.trans hld).le⟩
    have hC : C ∈ I := hCI ⟨(heu.trans huC).le,le_rfl⟩
    exact exists_scalar_compact_horizon_family_of_regular hB ℱ hBa hind hnull R
      A (l n) x (u n) C hAl (hlx n) (hxu n) huC (R.ordConnected.out hA hC)
  exact ⟨fun n => Classical.choice (hex n)⟩

/-- An event contained almost surely in every event whose actual
probabilities tend to zero has probability zero. No independence is used. -/
theorem measure_eq_zero_of_ae_subset_probability_tendsto_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Set Ω) (E : ℕ → Set Ω) (hAE : ∀ n, A ≤ᵐ[P] E n)
    (hlim : Tendsto (fun n => P.real (E n)) atTop (𝓝 0)) : P A = 0 := by
  have hp (n) : P.real A ≤ P.real (E n) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (hAE n))
  have hz : P.real A = 0 := le_antisymm (ge_of_tendsto' hlim hp) measureReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (P A)).mp hz).resolve_right (measure_ne_top P A)

section Limits
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
/-- Actual same-basis lower compact hitting probabilities vanish when the
source scale tends to negative infinity at the lower physical end. -/
theorem lower_compact_exit_probability_tendsto_zero
    (l : ℕ → ℝ) (u x : ℝ) (hlx : ∀ n, l n < x) (hxu : x < u)
    (hlI : ∀ n, l n ∈ I) (huI : u ∈ I)
    (F : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b (l n) u x)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (l n)) atTop atBot) :
    Tendsto (fun n => P.real {ω | (F n).exitLocation ω = l n}) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => scalarScalePrimitive a b c k u-
      scalarScalePrimitive a b c k (l n)) atTop atTop := by
    simpa only [sub_eq_add_neg,Function.comp_apply] using tendsto_atTop_add_const_left atTop
      (scalarScalePrimitive a b c k u) (tendsto_neg_atBot_atTop.comp hscale)
  have hh := (show Tendsto (fun _ : ℕ => scalarScalePrimitive a b c k u-
    scalarScalePrimitive a b c k x) atTop (𝓝 (scalarScalePrimitive a b c k u-
      scalarScalePrimitive a b c k x)) from tendsto_const_nhds).div_atTop hd
  exact hh.congr (fun n => ((F n).exit_endpoint_probabilities R (hlx n) hxu hc hk (hlI n) huI).2.symm)

include R in
/-- Actual same-basis upper compact hitting probabilities vanish when the
source scale tends to positive infinity at the upper physical end. -/
theorem upper_compact_exit_probability_tendsto_zero
    (l : ℝ) (u : ℕ → ℝ) (x : ℝ) (hlx : l < x) (hxu : ∀ n, x < u n)
    (hlI : l ∈ I) (huI : ∀ n, u n ∈ I)
    (F : ∀ n, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l (u n) x)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (u n)) atTop atTop) :
    Tendsto (fun n => P.real {ω | (F n).exitLocation ω = u n}) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => scalarScalePrimitive a b c k (u n)-
      scalarScalePrimitive a b c k l) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop
      (-scalarScalePrimitive a b c k l) hscale
  have hh := (show Tendsto (fun _ : ℕ => scalarScalePrimitive a b c k x-
    scalarScalePrimitive a b c k l) atTop (𝓝 (scalarScalePrimitive a b c k x-
      scalarScalePrimitive a b c k l)) from tendsto_const_nhds).div_atTop hd
  exact hh.congr (fun n => ((F n).exit_endpoint_probabilities R hlx (hxu n) hc hk hlI (huI n)).1.symm)
end Limits
end InterlacingDiffusions.Stochastic
