module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! Consistency of actual scalar solutions on nested compact intervals and
increasing finite horizons, under the exact (R) source assumption. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Nested actual compact exits are ordered and the original paths agree
through the smaller exit. Both conclusions are proved from the given canonical
equations, not added as consistency premises. -/
theorem scalar_nested_exit_consistent_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u L U x : ℝ} (hLl : L ≤ l) (hxu : x < u) (hlx : l < x) (huU : u ≤ U)
    (hI : Icc L U ⊆ I) {T V : ℝ≥0} (hT : 0 < T) (hV : 0 < V) (hTV : T ≤ V)
    {α β : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b α)
    (Q : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b β)
    (hSc : ∀ ω, Continuous (fun t => S.path t ω))
    (hQc : ∀ ω, Continuous (fun t => Q.path t ω))
    (hα : ∀ ω, α ω = scalarInteriorExit S.path l u T ω)
    (hβ : ∀ ω, β ω = scalarInteriorExit Q.path L U V ω)
    (hS0 : S.path 0 =ᵐ[P] fun _ => x) (hQ0 : Q.path 0 =ᵐ[P] fun _ => x) :
    ∀ᵐ ω ∂P, α ω ≤ β ω ∧ ∀ t, t ≤ α ω → S.path t ω = Q.path t ω := by
  let q := fun t ω => min (scalarInteriorSensor S.path l u t ω) (scalarInteriorSensor Q.path L U t ω)
  let κ := boundedClosedExitTime q (min T V)
  have hκ (ω : Ω) : κ ω = min (α ω) (β ω) := by
    dsimp only [κ, q]
    rw [hα ω, hβ ω]
    exact boundedClosedExitTime_min_sensor_horizon
      (scalarInteriorSensor S.path l u) (scalarInteriorSensor Q.path L U) T V ω
  have hκS : ∀ ω, κ ω ≤ α ω := fun ω => (hκ ω).trans_le (min_le_left _ _)
  have hκQ : ∀ ω, κ ω ≤ β ω := fun ω => (hκ ω).trans_le (min_le_right _ _)
  let S' := S.scalarRestrict κ (Eventually.of_forall hκS)
  let Q' := Q.scalarRestrict κ (Eventually.of_forall hκQ)
  have hqa : StronglyAdapted ℱ q := by
    intro t
    exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((scalarInteriorSensor_adapted ℱ S.path l u S.adapted) t).prodMk
        ((scalarInteriorSensor_adapted ℱ Q.path L U Q.adapted) t))
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := Eventually.of_forall fun ω =>
    (scalarInteriorSensor_continuous S.path l u ω (hSc ω)).min
      (scalarInteriorSensor_continuous Q.path L U ω (hQc ω))
  have hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → S'.path t ω ∈ Icc L U := by
    filter_upwards [hS0] with ω h0 t ht
    apply Icc_subset_Icc hLl huU
    exact scalarInteriorExit_bounds S.path l u T ω (hSc ω) hT
      (by rw [h0]; exact hlx) (by rw [h0]; exact hxu) (by rw [← hα ω]; exact ht.trans (hκS ω))
  have hQD : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → Q'.path t ω ∈ Icc L U := by
    filter_upwards [hQ0] with ω h0 t ht
    exact scalarInteriorExit_bounds Q.path L U V ω (hQc ω) hV
      (by rw [h0]; exact hLl.trans_lt hlx) (by rw [h0]; exact hxu.trans_le huU)
      (by rw [← hβ ω]; exact ht.trans (hκQ ω))
  have hpath := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
    (hLl.trans ((hlx.trans hxu).le.trans huU)) hI hqa hqc S' Q' hSD hQD (hS0.trans hQ0.symm)
  filter_upwards [hpath] with ω he
  have hαT : α ω ≤ T := by rw [hα ω]; exact boundedClosedExitTime_le _ _ _
  have horder : α ω ≤ β ω := by
    by_contra hn
    have hlt : β ω < α ω := lt_of_not_ge hn
    have hβV : scalarInteriorExit Q.path L U V ω < V := by rw [← hβ ω]; exact hlt.trans_le (hαT.trans hTV)
    have hz := boundedClosedExitTime_touch (scalarInteriorSensor Q.path L U) V ω
      (scalarInteriorSensor_continuous Q.path L U ω (hQc ω)) hβV
    have hspos := boundedClosedExitTime_before (scalarInteriorSensor S.path l u) T ω
      (β ω) (by change β ω < scalarInteriorExit S.path l u T ω; rw [← hα ω]; exact hlt)
    change 0 < min (S.path (β ω) ω-l) (u-S.path (β ω) ω) at hspos
    have hp : S.path (β ω) ω = Q.path (β ω) ω := he _ (by change β ω ≤ κ ω; rw [hκ ω]; exact le_min hlt.le le_rfl)
    change scalarInteriorSensor Q.path L U (scalarInteriorExit Q.path L U V ω) ω ≤ 0 at hz
    rw [← hβ ω] at hz
    change min (Q.path (β ω) ω-L) (U-Q.path (β ω) ω) ≤ 0 at hz
    rw [← hp] at hz
    have hsmall := lt_min_iff.mp hspos
    have hlarge : 0 < min (S.path (β ω) ω-L) (U-S.path (β ω) ω) :=
      lt_min (by linarith [hsmall.1]) (by linarith [hsmall.2])
    exact (not_le_of_gt hlarge) hz
  refine ⟨horder, ?_⟩
  intro t ht
  apply he t
  change t ≤ κ ω
  rw [hκ ω, min_eq_left horder]
  exact ht

/-- The actual bounded-noise (R) constructors on nested compact intervals
are consistent on the original Brownian basis. -/
theorem ScalarStoppedPrefixSDE.nested_consistent_of_regular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u L U x : ℝ} (hLl : L ≤ l) (hxu : x < u) (hlx : l < x) (huU : u ≤ U)
    (hI : Icc L U ⊆ I) {T V : ℝ≥0} (hT : 0 < T) (hV : 0 < V) (hTV : T ≤ V)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b l u x T)
    (Q : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b L U x V)
    (CS CQ : ℝ≥0) (hCS : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (CS : ℝ))
    (hCQ : ∀ᵐ ω ∂P, ∀ t, ‖Q.noise t ω‖ ≤ (CQ : ℝ)) :
    ∀ᵐ ω ∂P, scalarInteriorExit S.path l u T ω ≤ scalarInteriorExit Q.path L U V ω ∧
      ∀ t, t ≤ scalarInteriorExit S.path l u T ω → S.path t ω = Q.path t ω := by
  exact scalar_nested_exit_consistent_of_regular hB ℱ hBa hind R hLl hxu hlx huU hI hT hV hTV
    (S.toUnreflected CS hCS) (Q.toUnreflected CQ hCQ) S.continuous_path Q.continuous_path
    (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall S.initial) (Eventually.of_forall Q.initial)

end InterlacingDiffusions.Stochastic
