module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimit
import Mathlib.Tactic

/-! Actual uncapped compact killed discounted occupation equals the
constructively proved source-(R) Dirichlet resolvent. The same actual process
works for every positive discount and every source-continuous forcing. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The observation caps tend to infinity, so every strictly positive
discount removes the proved surviving-cap residual. -/
theorem scalarInteriorHorizon_discount_tendsto (rate : ℝ) (hRate : 0 < rate) (D : ℝ) :
    Tendsto (fun n => Real.exp (-rate*(scalarInteriorHorizon n : ℝ))*D) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => (scalarInteriorHorizon n : ℝ)) atTop atTop := by
    simpa only [scalarInteriorHorizon,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hRate) hh)
  simpa only [Function.comp_apply,zero_mul] using he.mul_const D

namespace ScalarCompactHorizonFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The true compact killed occupation is integrable and represents the
actual constructed positive-discount Dirichlet solution. No finite-exit,
Poisson-solution, formula, or cap-compatibility premise is supplied. -/
theorem discountOccupation_eq_compactDirichletResolvent
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A C : ℝ} (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (rate : ℝ) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    Integrable (F.discountOccupation rate f) P ∧
      (∫ ω, F.discountOccupation rate f ω ∂P) =
        R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf x := by
  let v := R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf
  have hseg : Icc l u ⊆ Ioo A C := fun z hz => ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩
  have hlocalI : Icc l u ⊆ I := fun z hz => hI ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩
  have ha : ∀ z ∈ Icc l u, 0 ≤ a z := fun z hz => (R.positive z (hlocalI hz)).le
  obtain ⟨hv,hODE,hvl,hvu⟩ := R.compactDirichletResolvent_spec hAl (hlx.trans hxu) huC hI hRate f hf
  have hc (n) : (F.prefix_data n).ExitDiscountKilledIdentity rate v f :=
    (F.prefix_data n).exit_discount_poisson_killed (F.noise_cap n) (F.noise_bound n)
      (scalarInteriorHorizon_pos n) hlx hxu ha rate isOpen_Ioo v f hv hseg hODE hvl hvu
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn (hf.mono hlocalI)
  let N : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  have hN : ∀ z ∈ Icc l u, ‖f z‖ ≤ (N : ℝ) := fun z hz => (hD z hz).trans (le_max_left _ _)
  have hlimit := F.discountOccupation_integrable_tendsto R hlx hxu hlocalI rate hRate f
    (hf.mono hlocalI) N hN (fun n => (hc n).2.1)
  obtain ⟨V,hV⟩ := R.compactDirichletResolvent_bounded hAl (hlx.trans hxu) huC hI hRate f hf
  have hzero : Tendsto (fun n => ∫ ω, (F.prefix_data n).discountCapResidual rate v ω ∂P) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (fun n => (F.prefix_data n).discountCapResidual_integral_norm_le
        (scalarInteriorHorizon_pos n) hlx hxu rate v V hV)
    exact scalarInteriorHorizon_discount_tendsto rate hRate V
  have hvalue : Tendsto (fun n => ∫ ω, F.cappedDiscountOccupation n rate f ω ∂P)
      atTop (𝓝 (v x)) := by
    have hh := (show Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)) from tendsto_const_nhds).sub hzero
    simp only [sub_zero] at hh
    exact hh.congr (fun n => (hc n).2.2.symm)
  exact ⟨hlimit.1,tendsto_nhds_unique hlimit.2 hvalue⟩
end ScalarCompactHorizonFamily

/-- Exact source regularity constructs one actual adapted, continuous compact
process and its genuine stopping-time exit, with the full uncapped discounted
resolvent identity for all positive discounts and source-continuous tests. -/
theorem exists_scalar_uncapped_compact_resolvent_occupation_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) :
    ∃ F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x,
      StronglyAdapted ℱ F.path ∧ (∀ ω, F.path 0 ω = x) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => F.path t ω) ∧ ∀ t, F.path t ω ∈ Icc l u) ∧
      IsStoppingTime ℱ F.exitTime ∧ (∀ᵐ ω ∂P, F.exitTime ω = F.physicalExitTime ω) ∧
      ∀ (rate : ℝ) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : ContinuousOn f I),
        Integrable (F.discountOccupation rate f) P ∧
        (∫ ω, F.discountOccupation rate f ω ∂P) =
          R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf x := by
  obtain ⟨F⟩ := exists_scalar_compact_horizon_family_of_regular hB ℱ hBa hind hnull
    R A l x u C hAl hlx hxu huC hI
  have hs : Icc l u ⊆ I := fun z hz => hI ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩
  refine ⟨F,F.path_adapted,F.path_initial,?_,F.exitTime_isStoppingTime,
    F.exitTime_eq_physical R hlx hxu hs,?_⟩
  · filter_upwards [F.path_continuous R hlx hxu hs,F.path_mem_compact R hlx hxu hs] with ω hc hb
    exact ⟨hc,hb⟩
  · intro rate hRate f hf
    exact F.discountOccupation_eq_compactDirichletResolvent R hAl hlx hxu huC hI rate hRate f hf

end InterlacingDiffusions.Stochastic
