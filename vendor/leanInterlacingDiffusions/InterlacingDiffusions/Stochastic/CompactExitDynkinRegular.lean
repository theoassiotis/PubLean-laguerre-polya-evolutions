module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinGreen
public import InterlacingDiffusions.Analysis.ScalarDiffusionRegularBoundedExistence
import Mathlib.Tactic

/-! The exact interior source assumption (R) constructs an actual same-basis
scalar stopped diffusion satisfying Dynkin, Green occupation, and a genuine
expected capped exit bound. All auxiliary cap and test extensions are supplied. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- One actual source-(R) process supplies all local C² Dynkin tests and all
continuous Green occupation tests at its genuine compact exit. The expected
capped exit bound uses the actual nonnegative Dirichlet Green potential. -/
theorem exists_scalar_compact_exit_dynkin_green_of_regular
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
      (∀ v : ℝ → ℝ, ContDiffOn ℝ 2 v I → S.ExitDynkinIdentity v) ∧
      (∀ f : ℝ → ℝ, ContinuousOn f I → S.ExitGreenIdentity x 1 f) ∧
      Integrable (fun ω => (scalarInteriorExit S.path l u T ω : ℝ)) P ∧
        (∫ ω, (scalarInteriorExit S.path l u T ω : ℝ) ∂P) ≤
          scalarDirichletPotential a b x 1 l u (fun _ => 1) x := by
  obtain ⟨S,D,hD⟩ := exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull
    R A l x u C hAl hlx hxu huC hI T hT
  have hseg : Icc l u ⊆ I := fun z hz => hI ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩
  have hl : l ∈ I := hseg ⟨le_rfl,(hlx.trans hxu).le⟩
  have hu : u ∈ I := hseg ⟨(hlx.trans hxu).le,le_rfl⟩
  have hx : x ∈ I := hseg ⟨hlx.le,hxu.le⟩
  refine ⟨S,?_,?_,?_⟩
  · intro v hv
    exact S.exit_dynkin_local D hD hT hlx hxu (fun z hz => (R.positive z (hseg hz)).le)
      R.isOpen v hv hseg
  · intro f hf
    exact S.exit_green_occupation R D hD hT hlx hxu hx (by norm_num) hl hu f hf
  · exact S.expected_exit_le_green_potential R D hD hT hlx hxu hx (by norm_num) hl hu

end InterlacingDiffusions.Stochastic
