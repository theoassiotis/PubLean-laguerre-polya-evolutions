module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularStoppedWeakLaw
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeUniqueness

/-! Cross-space uniqueness for the actual killed interior lifetime marginals. -/

set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

theorem exists_regular_family_for_exhaustion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x : ℝ} (E : ScalarInteriorExhaustion I x) :
    Nonempty (ScalarInteriorFamily P B hB ℱ hBa hind a b E) := by
  have hex (n : ℕ) : ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun y => Real.sqrt (2*a y)) b (E.lower n) (E.upper n) x (scalarInteriorHorizon n),
      ∃ C : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ) := by
    obtain ⟨A, C, hAl, huC, hAC⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact exists_scalar_stopped_diffusion_bounded_of_regular hB ℱ hBa hind hnull R
      A (E.lower n) x (E.upper n) C hAl (E.lower_initial n) (E.upper_initial n) huC hAC
      (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n)
  choose S cap hcap using hex
  refine ⟨{ prefix_data := S, noise_cap := cap, noise_bound := hcap, consistent := ?_ }⟩
  intro n m hnm
  exact ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    (E.lower_antitone hnm) (E.upper_initial n) (E.lower_initial n) (E.upper_monotone hnm)
    (E.inside m) (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos m)
    (scalarInteriorHorizon_monotone hnm) (S n) (S m) (cap n) (cap m) (hcap n) (hcap m)


/-- Actual cross-space lifetime killed-marginal equality, first on a shared
exhaustion. Both finite spatial cutoffs and artificial time caps are removed
by the proved increasing-set law limit. -/
theorem regular_lifetime_killedLaw_eq_same_exhaustion
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C)
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q)
    (hnullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnullQ : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hindB a b E)
    (G : ScalarInteriorFamily Q C hC 𝒢 hCa hindC a b E) (t : ℝ≥0) :
    F.killedLaw t = G.killedLaw t := by
  have hp (n : ℕ) : (F.prefix_data n).killedLaw t = (G.prefix_data n).killedLaw t := by
    obtain ⟨A,D,hAl,huD,hAD⟩ := E.outer_margin R.isOpen R.ordConnected n
    exact regular_bounded_stopped_killedLaw_eq hB hC ℱ 𝒢 hBa hCa hindB hindC hnullP hnullQ
      R A (E.lower n) x (E.upper n) D hAl (E.lower_initial n) (E.upper_initial n) huD hAD
      (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n) (F.prefix_data n) (G.prefix_data n)
      (F.noise_cap n) (G.noise_cap n) (F.noise_bound n) (G.noise_bound n) t
  apply Measure.ext
  intro A hA
  rw [F.killedLaw_apply_eq_iSup t hA,G.killedLaw_apply_eq_iSup t hA]
  congr 1
  funext n
  exact congrArg (fun μ : Measure ℝ => μ A) (hp n)

/-- Actual interior-lifetime killed marginals are independent of the supplied
Brownian probability space and of both compact exhaustions. This is a weak
law theorem for the constructed family carrier, not a Markov or endpoint
classification assertion. -/
theorem regular_lifetime_killedLaw_eq
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C)
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q)
    (hnullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnullQ : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {x : ℝ} {E D : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hindB a b E)
    (G : ScalarInteriorFamily Q C hC 𝒢 hCa hindC a b D) (t : ℝ≥0) :
    F.killedLaw t = G.killedLaw t := by
  obtain ⟨G₀⟩ := exists_regular_family_for_exhaustion hC 𝒢 hCa hindC hnullQ R E
  exact (regular_lifetime_killedLaw_eq_same_exhaustion hB hC ℱ 𝒢 hBa hCa hindB hindC
    hnullP hnullQ R F G₀ t).trans (G₀.killedLaw_eq_on_same_basis R G t)

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
