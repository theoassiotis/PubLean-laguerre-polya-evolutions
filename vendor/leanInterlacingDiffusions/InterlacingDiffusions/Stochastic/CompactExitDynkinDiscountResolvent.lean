module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountResidual
public import InterlacingDiffusions.Analysis.CompactDirichletResolvent
import Mathlib.Tactic




@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The genuine source-(R) positive-discount Dirichlet resolvent represents
actual killed occupation at every finite horizon with a proved uniform
exponential cap-residual bound. No Poisson solution or formula is assumed. -/
theorem exists_scalar_compact_resolvent_occupation_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (rate : ℝ) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ∃ D : ℝ≥0,
      (∀ z ∈ Icc l u, ‖R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf z‖ ≤ (D : ℝ)) ∧
      ∀ T : ℝ≥0, 0 < T →
      ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T,
        S.ExitDiscountKilledIdentity rate
          (R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf) f ∧
        ‖∫ ω, S.discountCapResidual rate
          (R.compactDirichletResolvent hAl (hlx.trans hxu) huC hI hRate f hf) ω ∂P‖ ≤
            Real.exp (-rate*(T : ℝ))*(D : ℝ) := by
  obtain ⟨hv,hODE,hvl,hvu⟩ := R.compactDirichletResolvent_spec hAl (hlx.trans hxu) huC hI hRate f hf
  obtain ⟨D,hD⟩ := R.compactDirichletResolvent_bounded hAl (hlx.trans hxu) huC hI hRate f hf
  refine ⟨D,hD,?_⟩
  intro T hT
  obtain ⟨S,N,hN⟩ := exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull
    R A l x u C hAl hlx hxu huC hI T hT
  have hseg : Icc l u ⊆ Ioo A C := fun z hz => ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩
  have ha : ∀ z ∈ Icc l u, 0 ≤ a z :=
    fun z hz => (R.positive z (hI ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩)).le
  exact ⟨S,S.exit_discount_poisson_killed N hN hT hlx hxu ha rate isOpen_Ioo _ f hv hseg hODE hvl hvu,
    S.discountCapResidual_integral_norm_le hT hlx hxu rate _ D hD⟩

end InterlacingDiffusions.Stochastic
