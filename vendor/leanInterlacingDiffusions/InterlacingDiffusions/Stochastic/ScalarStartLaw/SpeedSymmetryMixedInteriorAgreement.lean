module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSourceSDER
public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! Same-basis agreement between the actual mixed compact path and the
interior scalar producer through their first contact with either wall. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

private theorem push_zero_before_wall
    (k : StieltjesFunction ℝ≥0) (hc : Continuous k) (h0 : k 0 = 0)
    {Z : ℝ≥0 → ℝ} {e : ℝ} {τ T : ℝ≥0} (hτ : τ ≤ T)
    (contact : ∀ᵐ t ∂k.measure.restrict (Iic T), Z t = e)
    (away : ∀ t < τ, Z t ≠ e) : ∀ t ≤ τ, k t = 0 := by
  intro t ht
  by_cases hτ₀ : τ = 0
  · have hZero : t = 0 := le_antisymm (hτ₀ ▸ ht) bot_le
    rw [hZero, h0]
  have hC : IsClosed {v | k v = 0} := isClosed_eq hc continuous_const
  have htC : t ∈ closure (Ico 0 τ) := by
    rw [closure_Ico (Ne.symm hτ₀)]
    exact ⟨bot_le, ht⟩
  apply hC.closure_subset_iff.mpr _ htC
  intro r hr
  have hIocZero : k.measure.restrict (Iic T) (Ioc 0 r) = 0 :=
    measure_mono_null (fun v hv => away v (hv.2.trans_lt hr.2)) (ae_iff.mp contact)
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc 0 r ⊆ Iic T from fun _ hz => hz.2.trans (hr.2.le.trans hτ))]
    at hIocZero
  exact (Reflection.stieltjes_eq_of_measure_Ioc_zero k bot_le hIocZero).symm.trans h0

/-- Both source-coordinate regulators vanish through first contact with
either wall, so the actual path has the exact unreflected source equation
on that compact prefix. -/
theorem exists_unreflected_before_first_wall (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) (T : ℝ≥0) :
    ∃ Q : UnreflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      (scalarInteriorExit F.path l u T), Q.path = F.path := by
  obtain ⟨S,hPath⟩ := F.exists_source_reflectedPrefixEquation R hc hAl hlu huC hseg hnull T
  let τ := scalarInteriorExit F.path l u T
  have hτ (ω : Ω) : τ ω ≤ T := boundedClosedExitTime_le _ _ _
  have hInactive : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, S.lowerPush ω t = 0 ∧ S.upperPush ω t = 0 := by
    filter_upwards [S.lower_contact, S.upper_contact, S.continuous_lower, S.continuous_upper,
      S.lower_zero,S.upper_zero] with ω hL hU hLC hUC hL₀ hU₀ t ht
    have hInt (r : ℝ≥0) (hr : r < τ ω) : S.path r ω ∈ Ioo l u := by
      have hr' := boundedClosedExitTime_before (scalarInteriorSensor F.path l u) T ω r hr
      rw [hPath]
      exact ⟨sub_pos.mp (lt_min_iff.mp hr').1,sub_pos.mp (lt_min_iff.mp hr').2⟩
    exact ⟨push_zero_before_wall (S.lowerPush ω) hLC hL₀ (hτ ω) hL
      (fun r hr => (hInt r hr).1.ne') t ht,
      push_zero_before_wall (S.upperPush ω) hUC hU₀ (hτ ω) hU
        (fun r hr => (hInt r hr).2.ne) t ht⟩
  refine ⟨{
    path := S.path
    noise := S.noise
    drift := S.drift
    adapted := S.adapted
    continuous_path := S.continuous_path
    noise_adapted := S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := S.drift_adapted
    drift_continuous := S.drift_continuous
    drift_integrable := S.drift_integrable
    noise_prefix := S.noise_prefix.mono fun ω h t ht => h t (ht.trans (hτ ω))
    drift_prefix := S.drift_prefix.mono fun ω h t ht => h t (ht.trans (hτ ω))
    integral_equation := ?_ },hPath⟩
  filter_upwards [S.integral_equation,hInactive] with ω hS hR t ht
  simpa only [(hR t ht).1,(hR t ht).2,sub_self,sub_zero] using hS t (ht.trans (hτ ω))

/-- Up to the actual first exit of the strict compact interval, the mixed
path and a genuine compact scalar driver on the same Brownian basis agree
through the cutoff, including a hit before the observation cap. -/
theorem mixedPath_agrees_with_regular_compact_prefix
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {T : ℝ≥0} (hT : 0 < T)
    (V : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b l u x T)
    (D : ℝ≥0) (hD : ∀ᵐ ω ∂P, ∀ t, ‖V.noise t ω‖ ≤ (D : ℝ)) (reflectLower : Bool) :
    ∀ᵐ ω ∂P, scalarInteriorExit F.path l u T ω = scalarInteriorExit V.path l u T ω ∧
      ∀ t ≤ scalarInteriorExit V.path l u T ω, F.mixedPath reflectLower t ω = V.path t ω := by
  have hlu := hlx.trans hxu
  have hSmall : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hSmall.trans hseg
  have hRegular := F.path_regular R hc hAl hlu huC hseg
  obtain ⟨S,hPath⟩ := F.exists_unreflected_before_first_wall R hc hAl hlu huC hseg hnull T
  let U := V.toUnreflected D hD
  let α := scalarInteriorExit F.path l u T
  let β := scalarInteriorExit V.path l u T
  let q := fun t ω => min (scalarInteriorSensor F.path l u t ω) (scalarInteriorSensor V.path l u t ω)
  let κ := boundedClosedExitTime q T
  have hκ (ω : Ω) : κ ω = min (α ω) (β ω) := by
    simpa only [κ,q,α,β,scalarInteriorExit,min_self] using boundedClosedExitTime_min_sensor_horizon
      (scalarInteriorSensor F.path l u) (scalarInteriorSensor V.path l u) T T ω
  have hκS (ω : Ω) : κ ω ≤ α ω := (hκ ω).trans_le (min_le_left _ _)
  have hκU (ω : Ω) : κ ω ≤ β ω := (hκ ω).trans_le (min_le_right _ _)
  let S' := S.scalarRestrict κ (Eventually.of_forall hκS)
  let U' := U.scalarRestrict κ (Eventually.of_forall hκU)
  have hqa : StronglyAdapted ℱ q := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((scalarInteriorSensor_adapted ℱ F.path l u F.path_adapted) t).prodMk
        ((scalarInteriorSensor_adapted ℱ V.path l u V.adapted) t))
  have hqc : ∀ᵐ ω ∂P, Continuous (q · ω) := hRegular.mono fun ω hω =>
    (scalarInteriorSensor_continuous F.path l u ω hω.1).min
      (scalarInteriorSensor_continuous V.path l u ω (V.continuous_path ω))
  have hSD : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, S'.path t ω ∈ Icc l u := by
    filter_upwards [hRegular] with ω hω t _
    change S.path t ω ∈ Icc l u
    rw [hPath]
    exact hω.2 t
  have hUD : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, U'.path t ω ∈ Icc l u :=
    Eventually.of_forall fun ω t ht => V.prefix_bounds hT hlx hxu ω (ht.trans (hκU ω))
  have hInit : S'.path 0 =ᵐ[P] U'.path 0 := by
    apply Eventually.of_forall
    intro ω
    change S.path 0 ω = V.path 0 ω
    rw [hPath, F.path_initial R hc hseg (hSmall ⟨hlx.le,hxu.le⟩), V.initial]
  have hUniq := scalar_unreflected_pathwise_unique_of_regular hB ℱ hBa hind R
    hlu.le hI hqa hqc S' U' hSD hUD hInit
  filter_upwards [hUniq,hRegular,F.mixedClock_eq_source_exit R hc hAl hlu huC hseg reflectLower]
    with ω hUniqω hReg hMixedClock
  have hSame (t : ℝ≥0) (ht : t ≤ κ ω) : F.path t ω = V.path t ω := by
    have he := hUniqω t ht
    change S.path t ω = V.path t ω at he
    rwa [hPath] at he
  have he : α ω = β ω := by
    apply scalar_closedExit_eq_of_shared_prefix _ _ T ω
      (scalarInteriorSensor_continuous F.path l u ω hReg.1)
      (scalarInteriorSensor_continuous V.path l u ω (V.continuous_path ω))
    intro t ht
    have hκt : t ≤ κ ω := by rw [hκ ω]; exact ht
    change min (F.path t ω - l) (u - F.path t ω) = min (V.path t ω - l) (u - V.path t ω)
    rw [hSame t hκt]
  have hGeom : α ω = min (compactScalarOneWallExit false l u F.path T ω)
      (compactScalarOneWallExit true l u F.path T ω) := by
    change boundedClosedExitTime (fun t ω =>
      min (halfLineSensor true l F.path t ω) (halfLineSensor false u F.path t ω)) T ω =
      min (boundedClosedExitTime (halfLineSensor true l F.path) T ω)
        (boundedClosedExitTime (halfLineSensor false u F.path) T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon
      (halfLineSensor true l F.path) (halfLineSensor false u F.path) T T ω
  have hLimit : α ω ≤ F.mixedClock reflectLower T ω := by
    rw [hMixedClock T,hGeom]
    cases reflectLower
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨he,fun t ht => ?_⟩
  have ht' : t ≤ α ω := he.symm ▸ ht
  have htT : t ≤ T := ht'.trans (boundedClosedExitTime_le _ _ _)
  have hxτ : t ≤ F.mixedClock reflectLower T ω := ht'.trans hLimit
  rw [mixedPath,F.mixedClock_prefix reflectLower htT ω,min_eq_left hxτ]
  exact hSame t (by rw [hκ ω]; exact le_min ht' ht)

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
