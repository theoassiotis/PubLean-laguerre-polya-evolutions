module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorRestartParameter
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartCountable
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Cancellation at the first actual collision while every coordinate
survives the compact spatial killing. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Multiplying a future law by the past parameter's point mass keeps
the actual observed value of that parameter in each future integral. -/
private theorem integral_bind_initial_parameter {H D E : Type*}
    [MeasurableSpace H] [MeasurableSpace D] [MeasurableSpace E]
    (μ : Measure (H × D)) [IsFiniteMeasure μ]
    (K : Kernel D E) [IsMarkovKernel K]
    (G : H × E → ℝ) (hG : Measurable G) (C : ℝ) (hB : ∀ p, ‖G p‖ ≤ C) :
    (∫ p, G p ∂μ.bind ((Kernel.id : Kernel H H) ∥ₖ K)) =
      ∫ a, (∫ e, G (a.1,e) ∂K a.2) ∂μ := by
  let J := (Kernel.id : Kernel H H) ∥ₖ K
  let F : (H × D) × (H × E) → ℝ := G ∘ Prod.snd
  have hFin : IsFiniteMeasure (μ ⊗ₘ J) := inferInstance
  have hInt : Integrable F (μ ⊗ₘ J) :=
    (integrable_const C).mono' (hG.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun a => hB a.2))
  change (∫ p, G p ∂J ∘ₘ μ) = _
  rw [← Measure.snd_compProd μ J]
  change (∫ p, G p ∂Measure.map Prod.snd (μ ⊗ₘ J)) = _
  rw [integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable]
  change (∫ p, F p ∂μ ⊗ₘ J) = _
  rw [Measure.integral_compProd hInt]
  apply integral_congr_ae
  filter_upwards [] with a
  change (∫ p, G p ∂J a) = _
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hG.aestronglyMeasurable]

/-- A compact survival event at the terminal time factors at every
earlier sample time whose terminal observation is below the cap. -/
theorem compact_survival_split_at {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) {T V r : ℝ≥0} (hr : r ≤ T) (hTV : T < V) (ω : Ω)
    (hX : Continuous (fun v => X v ω)) :
    T < scalarInteriorExit X l u V ω ↔
      r < scalarInteriorExit X l u V ω ∧
      T-r < scalarInteriorExit (fun v => X (r+v)) l u V ω := by
  have hc : T-r < V-r :=
    lt_tsub_iff_left.mpr (by rwa [add_tsub_cancel_of_le hr])
  have hc' : T-r < V := tsub_le_self.trans_lt hTV
  have h := scalarInteriorExit_survives_timeShift_iff X l u V r (T-r) ω hX
  rw [add_tsub_cancel_of_le hr] at h
  exact h.trans (and_congr_right fun _ =>
    scalarInteriorExit_survival_eq_of_lt_caps (fun v => X (r+v)) l u hc hc' ω
      (hX.comp (continuous_const.add continuous_id)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}

/-- The actual complete coordinate paths, observed from the supplied clock. -/
def continuousVectorFuture (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hX : ∀ ω, Continuous (fun v => X v ω)) (r : Ω → ℝ≥0)
    (ω : Ω) (i : Fin n) : ContinuousMap ℝ≥0 ℝ :=
  ⟨fun v => X (r ω+v) ω i, (continuous_apply i).comp
    ((hX ω).comp (continuous_const.add continuous_id))⟩

theorem measurable_continuousVectorFuture (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hX : ∀ ω, Continuous (fun v => X v ω))
    (hXm : ∀ t, Measurable (X t)) (r : Ω → ℝ≥0) (hr : Measurable r) :
    Measurable (continuousVectorFuture X hX r) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_scalar_observation (fun v ω => X v ω i)
    (fun v => (measurable_pi_apply i).comp (hXm v))
    (fun ω => (continuous_apply i).comp (hX ω)) (fun ω => r ω+t) (hr.add measurable_const)

/-- Strict simultaneous survival of the literal free paths through observation. -/
def compactVectorSurvival (X : ℝ≥0 → Ω → Fin n → ℝ) (l u : ℝ)
    (V : ℝ≥0) (r : Ω → ℝ≥0) : Set Ω :=
  {ω | ∀ i, r ω < scalarInteriorExit (fun t ω => X t ω i) l u V ω}

theorem measurableSet_compactVectorSurvival_stopped
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω)) (l u : ℝ) (V : ℝ≥0)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    MeasurableSet[hr.measurableSpace] (compactVectorSurvival X l u V r) := by
  rw [show compactVectorSurvival X l u V r = ⋂ i : Fin n,
      {ω | r ω < scalarInteriorExit (fun t ω => X t ω i) l u V ω} by
    ext ω
    simp [compactVectorSurvival]]
  apply MeasurableSet.iInter
  intro i
  have hs := scalarInteriorExit_isStoppingTime ℱ (fun t ω => X t ω i) l u V
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (fun ω => (continuous_apply i).comp (hX ω))
  simpa only [compl_ofPred, not_le, WithTop.coe_lt_coe] using (hs.measurableSet_stopping_time_le hr).compl

/-- The stopped future law cancels the signed collision part, with a compact
survival gate and literal remaining time on every path. -/
theorem integral_compact_collision_alternating_eq_zero
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous (fun v => X v ω))
    (l u : ℝ) (V T : ℝ≥0) (hTV : T < V)
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ z, IsFiniteMeasure (μ z)]
    (K : Kernel (Fin n → ℝ) (Fin n → ContinuousMap ℝ≥0 ℝ)) [IsMarkovKernel K]
    (hK : ∀ z, K z = Measure.pi (fun i => μ (z i)))
    (hLaw : let r := cappedCollisionTime X T
      let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
      ∀ {D : Set Ω}, MeasurableSet[hr.measurableSpace] D →
        Measure.map (continuousVectorFuture X hX r) (P.restrict D) =
          (Measure.map (fun ω => X (r ω) ω) (P.restrict D)).bind K)
    (g : ℝ → ℝ) (hg : Measurable g)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω in collisionEvent X T ∩ compactVectorSurvival X l u V (fun _ => T),
      chamberAlternatingExtension f (fun i => g (X T ω i)) ∂P) = 0 := by
  let r := cappedCollisionTime X T
  let hr := cappedCollisionTime_isStoppingTime ℱ X hXa hX T
  let S := compactVectorSurvival X l u V r
  let D := collisionEvent X T ∩ S
  let v := fun ω => T-r ω
  let y := fun ω => X (r ω) ω
  let W := continuousVectorFuture X hX r
  let F := chamberAlternatingExtension f
  let G := compactJointSurvivalTest l u V g F
  have hG : Measurable G :=
    measurable_compactJointSurvivalTest l u V g hg F (measurable_chamberAlternatingExtension hf)
  have hb : ∀ q, ‖G q‖ ≤ (n.factorial : ℝ)*C :=
    norm_compactJointSurvivalTest_le l u V g F (mul_nonneg (by positivity) hC)
      (norm_chamberAlternatingExtension_le f C hC hB)
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hyn : Measurable[hr.measurableSpace] y := by
    convert measurable_stoppedValue (hXa.isStronglyProgressive_of_continuous hX) hr using 1
    funext ω
    simp only [y, r, stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hym : Measurable y := hyn.mono hr.measurableSpace_le le_rfl
  have hv : Measurable[hr.measurableSpace] v := by
    let : MeasurableSpace Ω := hr.measurableSpace
    have h : Measurable r := by
      simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
        hr.measurable.untopA
    exact measurable_const.sub h
  have hW := measurable_continuousVectorFuture X hX hXm r hrm
  have hCeq : collisionEvent X T = {ω | collisionSensor (y ω) ≤ 0} := by
    ext ω
    rw [mem_ofPred_eq, collisionSensor_nonpos_iff]
    exact ⟨not_injective_at_cappedCollisionTime X T ω (hX ω),
      fun h => ⟨r ω, cappedCollisionTime_le X T ω, h⟩⟩
  have hD : MeasurableSet[hr.measurableSpace] D := by
    have hS := measurableSet_compactVectorSurvival_stopped X hXa hX l u V hr
    have hC : MeasurableSet[hr.measurableSpace] (collisionEvent X T) := by
      rw [hCeq]
      exact (continuous_collisionSensor.measurable.comp hyn) measurableSet_Iic
    exact hC.inter hS
  have hDm : MeasurableSet D := hr.measurableSpace_le _ hD
  have hvW : Measurable (fun ω => (v ω,W ω)) := (hv.mono hr.measurableSpace_le le_rfl).prodMk hW
  have heval := map_parameter_future_eq_bind hr.measurableSpace_le hv hym hW K hLaw hD
  have hNext : (∫ ω in D, G (v ω,W ω) ∂P) = 0 := by
    rw [← integral_map hvW.aemeasurable hG.aestronglyMeasurable, heval,
      integral_bind_initial_parameter _ K G hG _ hb]
    have hObsAE : ∀ᵐ a ∂Measure.map (fun ω => (v ω,y ω)) (P.restrict D),
        collisionSensor a.2 ≤ 0 := by
      apply (ae_map_iff ((hv.mono hr.measurableSpace_le le_rfl).prodMk hym).aemeasurable
        ((continuous_collisionSensor.measurable.comp measurable_snd) measurableSet_Iic)).mpr
      filter_upwards [ae_restrict_mem hDm] with ω hω
      change ω ∈ {ω | collisionSensor (y ω) ≤ 0}
      exact hCeq ▸ hω.1
    have hZero : (fun a : ℝ≥0 × (Fin n → ℝ) => ∫ w, G (a.1,w) ∂K a.2) =ᵐ[
        Measure.map (fun ω => (v ω,y ω)) (P.restrict D)] fun _ => 0 := by
      filter_upwards [hObsAE] with a ha
      rw [hK]
      exact integral_compactJointSurvival_alternating_eq_zero μ l u V g hg a.1 f hf a.2
        ((collisionSensor_nonpos_iff _).mp ha)
    rw [integral_congr_ae hZero, integral_zero]
  let U : Set Ω := (fun ω => (v ω,W ω)) ⁻¹' compactJointSurvival l u V
  have hU : MeasurableSet U := hvW (measurableSet_compactJointSurvival l u V)
  have hUD : U ∩ D = collisionEvent X T ∩ compactVectorSurvival X l u V (fun _ => T) := by
    ext ω
    have hsplit (i : Fin n) := compact_survival_split_at (fun t ω => X t ω i) l u
      (cappedCollisionTime_le X T ω) hTV ω ((continuous_apply i).comp (hX ω))
    change (_ ∧ (ω ∈ collisionEvent X T ∧ _)) ↔ (ω ∈ collisionEvent X T ∧ _)
    have hUω : ω ∈ U ↔ ∀ i, v ω <
        scalarInteriorExit (fun t ω' => X (r ω+t) ω' i) l u V ω := by
      change (∀ i, v ω < compactContinuousPathExit l u V (W ω i)) ↔ _
      simp only [W, continuousVectorFuture]
      exact forall_congr' fun i => by rw [compactContinuousPathExit_eq]; rfl
    constructor
    · rintro ⟨hu,hc,hs⟩
      exact ⟨hc, fun i => (hsplit i).mpr ⟨hs i, (hUω.mp hu) i⟩⟩
    · rintro ⟨hc,hs⟩
      exact ⟨hUω.mpr (fun i => ((hsplit i).mp (hs i)).2), hc,
        fun i => ((hsplit i).mp (hs i)).1⟩
  have hGobs (ω : Ω) : G (v ω,W ω) = U.indicator (fun ω =>
      F (fun i => g (X T ω i))) ω := by
    have hT : r ω+v ω = T := add_tsub_cancel_of_le (cappedCollisionTime_le X T ω)
    by_cases hω : ω ∈ U
    · rw [Set.indicator_of_mem hω]
      unfold G compactJointSurvivalTest
      rw [Set.indicator_of_mem (show (v ω,W ω) ∈ compactJointSurvival l u V from hω)]
      simp only [W, continuousVectorFuture, ContinuousMap.coe_mk, hT]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_of_notMem (show (v ω,W ω) ∉ compactJointSurvival l u V from hω) _
  simpa only [hGobs, integral_indicator hU, Measure.restrict_restrict hU, hUD] using hNext

end InterlacingDiffusions.Stochastic.ScalarStartLaw
