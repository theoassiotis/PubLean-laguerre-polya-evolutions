module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountPoisson
import Mathlib.Tactic

/-! Exact-(R) actual discounted compact-exit identities. The stochastic
process and all auxiliary bounds are constructed; a Poisson candidate must
satisfy its ordinary analytic equation and genuine Dirichlet traces. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- One actual source-(R) process supplies every discounted local C² Dynkin
test. Every genuine Dirichlet Poisson solution then represents actual killed
occupation, with the original cap-survival residual retained explicitly. -/
theorem exists_scalar_compact_exit_discount_dynkin_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T,
      (∀ (rate : ℝ) (v : ℝ → ℝ), ContDiffOn ℝ 2 v I → S.ExitDiscountDynkinIdentity rate v) ∧
      (∀ (rate : ℝ) (v f : ℝ → ℝ), ContDiffOn ℝ 2 v I →
        (∀ z ∈ Icc l u, rate*v z-scalarDiffusionGenerator a b v z = f z) →
        v l = 0 → v u = 0 → S.ExitDiscountKilledIdentity rate v f) := by
  obtain ⟨S,D,hD⟩ := exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull
    R A l x u C hAl hlx hxu huC hI T hT
  have hseg : Icc l u ⊆ I := fun z hz => hI ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩
  have ha : ∀ z ∈ Icc l u, 0 ≤ a z := fun z hz => (R.positive z (hseg hz)).le
  refine ⟨S,?_,?_⟩
  · intro rate v hv
    exact S.exit_discount_dynkin_local D hD hT hlx hxu ha rate R.isOpen v hv hseg
  · intro rate v f hv hODE hvl hvu
    exact S.exit_discount_poisson_killed D hD hT hlx hxu ha rate R.isOpen v f hv hseg hODE hvl hvu

end InterlacingDiffusions.Stochastic
