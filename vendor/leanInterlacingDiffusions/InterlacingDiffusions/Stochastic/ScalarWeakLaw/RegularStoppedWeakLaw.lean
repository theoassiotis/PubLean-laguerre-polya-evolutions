module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularScaleModel
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.PathExitStop
public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! The joint compact stopped law on arbitrary supplied Brownian bases. -/

set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

theorem stoppedJoint_eq_of_prefix {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (T : ℝ≥0) (ω : Ω)
    (he : scalarInteriorExit X l u T ω = scalarInteriorExit Y l u T ω)
    (hp : ∀ t, t ≤ scalarInteriorExit X l u T ω → X t ω=Y t ω) :
    stoppedJoint X l u T ω = stoppedJoint Y l u T ω := by
  apply Prod.ext he
  funext t
  dsimp only [stoppedJoint]
  rw [←he]
  exact hp _ (min_le_right _ _)

/-- Exact-(R) actual compact scalar diffusions on two supplied Brownian bases
can be constructed with identical joint laws of their literal capped exit and
whole stopped path. The stochastic transport and law transport are actual
proved constructions; all deterministic scale choices are shared. -/
theorem exists_regular_stopped_joint_law
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C' : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C' Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C')
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C' t ω-C' s ω) inferInstance) (𝒢 s) Q)
    (hnullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnullQ : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A<l) (hlx : l<x) (hxu : x<u) (huC : u<C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0<T) :
    ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hindB
        (fun z => Real.sqrt (2*a z)) b l u x T,
    ∃ U : ScalarStoppedPrefixSDE Q C' hC 𝒢 hCa hindC
        (fun z => Real.sqrt (2*a z)) b l u x T,
      (∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ)) ∧
      (∃ D : ℝ≥0, ∀ᵐ ω ∂Q, ∀ t, ‖U.noise t ω‖ ≤ (D : ℝ)) ∧
      IdentDistrib (stoppedJoint S.path l u T) (stoppedJoint U.path l u T) P Q := by
  have hAC := hAl.trans (hlx.trans (hxu.trans huC))
  have hx : x ∈ I := hI ⟨(hAl.trans hlx).le,(hxu.trans huC).le⟩
  obtain ⟨M⟩ := exists_regular_scale_model R A C x hAC hI hx
  let s := scalarScalePrimitive a b x 1
  obtain ⟨Z⟩ := exists_global_scalar_bounded hB ℱ hBa hindB hnullP M.noise M.L M.D M.lip M.bound (s x)
  obtain ⟨Y⟩ := exists_global_scalar_bounded hC 𝒢 hCa hindC hnullQ M.noise M.L M.D M.lip M.bound (s x)
  obtain ⟨S,hS,hZS,hDS⟩ := M.toStopped R A l x u C hAl hlx hxu huC hI T hT Z
  obtain ⟨U,hU,hYU,hDU⟩ := M.toStopped R A l x u C hAl hlx hxu huC hI T hT Y
  have hlaw := global_scalar_path_identDistrib hB hC ℱ 𝒢 hBa hCa hindB hindC
    M.noise M.L M.D M.lip M.bound (s x) Z Y
  have hstop := stoppedJoint_identDistrib_of_pathLaw Z.path Y.path
    (Eventually.of_forall Z.continuous_path) (Eventually.of_forall Y.continuous_path)
    hlaw (s l) (s u) T
  let F := fun p : ℝ≥0 × RealPath => (p.1,fun t => M.inverse (p.2 t))
  have hF : Measurable F := measurable_fst.prodMk
    (Measurable.of_eval fun t => M.smooth.continuous.measurable.comp
      ((measurable_pi_apply t).comp measurable_snd))
  refine ⟨S,U,hDS,hDU,identDistrib_congr (hstop.comp hF) ?_ ?_⟩
  · apply Eventually.of_forall
    intro ω
    apply Prod.ext
    · exact hZS ω
    · funext t
      dsimp only [Function.comp_apply,F,stoppedJoint]
      rw [←hZS ω,hS]
  · apply Eventually.of_forall
    intro ω
    apply Prod.ext
    · exact hYU ω
    · funext t
      dsimp only [Function.comp_apply,F,stoppedJoint]
      rw [←hYU ω,hU]

/-- Cross-space compact stopped weak uniqueness for the actual bounded
continuation carrier. These bounds concern the auxiliary continuation and
are produced under (R); they impose no additional source condition on a,b. -/
theorem regular_bounded_stopped_joint_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C' : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C' Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C')
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C' t ω-C' s ω) inferInstance) (𝒢 s) Q)
    (hnullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnullQ : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A<l) (hlx : l<x) (hxu : x<u) (huC : u<C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0<T)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hindB (fun z => Real.sqrt (2*a z)) b l u x T)
    (U : ScalarStoppedPrefixSDE Q C' hC 𝒢 hCa hindC (fun z => Real.sqrt (2*a z)) b l u x T)
    (DS DU : ℝ≥0)
    (hDS : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (DS : ℝ))
    (hDU : ∀ᵐ ω ∂Q, ∀ t, ‖U.noise t ω‖ ≤ (DU : ℝ)) :
    IdentDistrib (stoppedJoint S.path l u T) (stoppedJoint U.path l u T) P Q := by
  obtain ⟨S₀,U₀,⟨D₀,hD₀⟩,⟨D₁,hD₁⟩,hlaw⟩ :=
    exists_regular_stopped_joint_law hB hC ℱ 𝒢 hBa hCa hindB hindC hnullP hnullQ
      R A l x u C hAl hlx hxu huC hI T hT
  have hsmall : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hI
  have hp := ScalarStoppedPrefixSDE.pathwise_unique_of_regular hB ℱ hBa hindB R
    hlx hxu hsmall hT S₀ S D₀ DS hD₀ hDS
  have hq := ScalarStoppedPrefixSDE.pathwise_unique_of_regular hC 𝒢 hCa hindC R
    hlx hxu hsmall hT U₀ U D₁ DU hD₁ hDU
  exact identDistrib_congr hlaw
    (hp.mono fun ω h => stoppedJoint_eq_of_prefix S₀.path S.path l u T ω h.1 h.2)
    (hq.mono fun ω h => stoppedJoint_eq_of_prefix U₀.path U.path l u T ω h.1 h.2)

theorem regular_bounded_stopped_killedLaw_eq
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C' : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C' Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C')
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C' t ω-C' s ω) inferInstance) (𝒢 s) Q)
    (hnullP : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hnullQ : ∀ N : Set Ω', MeasurableSet N → Q N=0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l x u C : ℝ) (hAl : A<l) (hlx : l<x) (hxu : x<u) (huC : u<C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0<T)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hindB (fun z => Real.sqrt (2*a z)) b l u x T)
    (U : ScalarStoppedPrefixSDE Q C' hC 𝒢 hCa hindC (fun z => Real.sqrt (2*a z)) b l u x T)
    (DS DU : ℝ≥0)
    (hDS : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (DS : ℝ))
    (hDU : ∀ᵐ ω ∂Q, ∀ t, ‖U.noise t ω‖ ≤ (DU : ℝ)) :
    ∀ t, S.killedLaw t = U.killedLaw t := by
  intro t
  have h := regular_bounded_stopped_joint_identDistrib hB hC ℱ 𝒢 hBa hCa hindB hindC
    hnullP hnullQ R A l x u C hAl hlx hxu huC hI T hT S U DS DU hDS hDU
  exact killedLaw_eq_of_stoppedJoint S.path U.path
    (fun t => ((S.adapted t).mono (ℱ.le t)).measurable)
    (fun t => ((U.adapted t).mono (𝒢.le t)).measurable) l u T h t

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
