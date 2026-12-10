module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScaleUniqueness
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks

/-! Exact-(R) same-Brownian strong uniqueness and equality of the actual
bounded compact-exit clocks. No uniqueness-in-law or Markov assertion follows
merely by naming these same-basis pathwise results. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Continuous sensors equal through the smaller actual exit have identical
bounded first-exit clocks. -/
theorem scalar_closedExit_eq_of_shared_prefix {Ω : Type*}
    (f g : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hf : Continuous (fun t => f t ω)) (hg : Continuous (fun t => g t ω))
    (heq : ∀ t, t ≤ min (boundedClosedExitTime f T ω) (boundedClosedExitTime g T ω) →
      f t ω = g t ω) : boundedClosedExitTime f T ω = boundedClosedExitTime g T ω := by
  apply le_antisymm
  · by_contra h
    have hlt := lt_of_not_ge h
    have hz := boundedClosedExitTime_touch g T ω hg (hlt.trans_le (boundedClosedExitTime_le f T ω))
    rw [← heq _ (le_min hlt.le le_rfl)] at hz
    exact (not_le_of_gt (boundedClosedExitTime_before f T ω _ hlt)) hz
  · by_contra h
    have hlt := lt_of_not_ge h
    have hz := boundedClosedExitTime_touch f T ω hf (hlt.trans_le (boundedClosedExitTime_le g T ω))
    rw [heq _ (le_min le_rfl hlt.le)] at hz
    exact (not_le_of_gt (boundedClosedExitTime_before g T ω _ hlt)) hz

/-- Two actual canonical original-coefficient equations stopped at their own
literal compact exits agree through that exit and have equal exit clocks.
Their auxiliary drift/noise after exit are unrestricted. -/
theorem scalar_compact_exit_pathwise_unique_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u x : ℝ} (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)
    {T : ℝ≥0} (hT : 0 < T) {α β : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b α)
    (U : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b β)
    (hSc : ∀ ω, Continuous (fun t => S.path t ω))
    (hUc : ∀ ω, Continuous (fun t => U.path t ω))
    (hα : ∀ ω, α ω = scalarInteriorExit S.path l u T ω)
    (hβ : ∀ ω, β ω = scalarInteriorExit U.path l u T ω)
    (hS0 : S.path 0 =ᵐ[P] fun _ => x) (hU0 : U.path 0 =ᵐ[P] fun _ => x) :
    ∀ᵐ ω ∂P, α ω = β ω ∧ ∀ t, t ≤ α ω → S.path t ω = U.path t ω := by
  let q := fun t ω => min (scalarInteriorSensor S.path l u t ω) (scalarInteriorSensor U.path l u t ω)
  let κ := boundedClosedExitTime q T
  have hκ (ω : Ω) : κ ω = min (α ω) (β ω) := by
    have h := boundedClosedExitTime_min_sensor_horizon
      (scalarInteriorSensor S.path l u) (scalarInteriorSensor U.path l u) T T ω
    dsimp only [κ, q]
    rw [hα ω, hβ ω]
    simpa only [min_self, scalarInteriorExit] using h
  have hκS : ∀ ω, κ ω ≤ α ω := fun ω => (hκ ω).trans_le (min_le_left _ _)
  have hκU : ∀ ω, κ ω ≤ β ω := fun ω => (hκ ω).trans_le (min_le_right _ _)
  let S' := S.scalarRestrict κ (Eventually.of_forall hκS)
  let U' := U.scalarRestrict κ (Eventually.of_forall hκU)
  have hqa : StronglyAdapted ℱ q := by
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((scalarInteriorSensor_adapted ℱ S.path l u S.adapted) t).prodMk
        ((scalarInteriorSensor_adapted ℱ U.path l u U.adapted) t))
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := Eventually.of_forall fun ω =>
    (scalarInteriorSensor_continuous S.path l u ω (hSc ω)).min
      (scalarInteriorSensor_continuous U.path l u ω (hUc ω))
  have hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → S'.path t ω ∈ Icc l u := by
    filter_upwards [hS0] with ω h0 t ht
    exact scalarInteriorExit_bounds S.path l u T ω (hSc ω) hT
      (by rw [h0]; exact hlx) (by rw [h0]; exact hxu) (by rw [← hα ω]; exact ht.trans (hκS ω))
  have hUD : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → U'.path t ω ∈ Icc l u := by
    filter_upwards [hU0] with ω h0 t ht
    exact scalarInteriorExit_bounds U.path l u T ω (hUc ω) hT
      (by rw [h0]; exact hlx) (by rw [h0]; exact hxu) (by rw [← hβ ω]; exact ht.trans (hκU ω))
  have hpath := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
    (hlx.trans hxu).le hI hqa hqc S' U' hSD hUD (hS0.trans hU0.symm)
  filter_upwards [hpath] with ω he
  have hcl : α ω = β ω := by
    rw [hα ω, hβ ω]
    apply scalar_closedExit_eq_of_shared_prefix _ _ T ω
      (scalarInteriorSensor_continuous S.path l u ω (hSc ω))
      (scalarInteriorSensor_continuous U.path l u ω (hUc ω))
    intro t ht
    have hst : t ≤ κ ω := by rw [hκ ω, hα ω, hβ ω]; exact ht
    have hp : S.path t ω = U.path t ω := he t hst
    dsimp only [scalarInteriorSensor]
    rw [hp]
  refine ⟨hcl, ?_⟩
  intro t ht
  apply he t
  change t ≤ κ ω
  rw [hκ ω, ← hcl, min_self]
  exact ht

/-- The actual bounded-continuation scalar producers are strongly unique on
the same Brownian basis, including their exact literal compact-exit clocks. -/
theorem ScalarStoppedPrefixSDE.pathwise_unique_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u x : ℝ} (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)
    {T : ℝ≥0} (hT : 0 < T)
    (S U : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b l u x T)
    (CS CU : ℝ≥0) (hCS : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (CS : ℝ))
    (hCU : ∀ᵐ ω ∂P, ∀ t, ‖U.noise t ω‖ ≤ (CU : ℝ)) :
    ∀ᵐ ω ∂P, scalarInteriorExit S.path l u T ω = scalarInteriorExit U.path l u T ω ∧
      ∀ t, t ≤ scalarInteriorExit S.path l u T ω → S.path t ω = U.path t ω := by
  exact scalar_compact_exit_pathwise_unique_of_regular hB ℱ hBa hind R hlx hxu hI hT
    (S.toUnreflected CS hCS) (U.toUnreflected CU hCU) S.continuous_path U.continuous_path
    (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall S.initial) (Eventually.of_forall U.initial)

end InterlacingDiffusions.Stochastic
