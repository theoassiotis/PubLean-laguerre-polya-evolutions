module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMIdentity

/-! Cofinal compact passage of the literal collision- and lifetime-killed
terminal measure. Only same-basis prefix consistency enters the passage. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The terminal observation of the vector killed at first collision or at
any coordinate's interior lifetime. Collision is checked on the entire
closed observation prefix. -/
def lifetimeCollisionKilledLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (ζ : Fin n → Ω → WithTop ℝ≥0) (T : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.map (X T) (P.restrict ((collisionEvent X T)ᶜ ∩ {ω | ∀ i, (T : WithTop ℝ≥0) < ζ i ω}))

instance isFiniteMeasure_lifetimeCollisionKilledLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℝ≥0 → Ω → Fin n → ℝ)
    (ζ : Fin n → Ω → WithTop ℝ≥0) (T : ℝ≥0) : IsFiniteMeasure (lifetimeCollisionKilledLaw P X ζ T) := by
  unfold lifetimeCollisionKilledLaw
  infer_instance

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (R : ScalarDiffusionRegularOn a b I) (x : Fin n → I) (N : ℕ)
    (hN : ∀ i, startingStage E (x i) ≤ N)
    (F : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b
      (exhaustionAtStart E (startingStage E (x i)) (mem_startingStage E (x i))))
    (S : ∀ j i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) b (E.lower (N+j)) (E.upper (N+j)) (x i).val
      (scalarInteriorHorizon (N+j)))
    (C : ℕ → Fin n → ℝ≥0) (hC : ∀ j i, ∀ᵐ ω ∂P, ∀ t, ‖(S j i).noise t ω‖ ≤ (C j i : ℝ))

include R hN hC in
private theorem collisionStage_path_eq (j : ℕ) (i : Fin n) :
    ∀ᵐ ω ∂P, scalarInteriorExit (S j i).path (E.lower (N+j)) (E.upper (N+j))
      (scalarInteriorHorizon (N+j)) ω = (F i).clock (N+j) ω ∧
      ∀ t ≤ (F i).clock (N+j) ω, (S j i).path t ω = (F i).path t ω := by
  let k := N+j
  let D := exhaustionAtStart E (startingStage E (x i)) (mem_startingStage E (x i))
  let X := F i
  let Y := S j i
  have hk : startingStage E (x i) ≤ k := (hN i).trans (Nat.le_add_right _ _)
  have hIn := stage_inside hk (mem_startingStage E (x i))
  have hl : D.lower k = E.lower k := by simp [D, exhaustionAtStart, max_eq_left hk]
  have hu : D.upper k = E.upper k := by simp [D, exhaustionAtStart, max_eq_left hk]
  have hYX := ScalarStoppedPrefixSDE.nested_consistent_of_regular (hB i) ℱ (hBa i) (hind i)
    R hl.le hIn.2 hIn.1 hu.ge (D.inside k) (scalarInteriorHorizon_pos k)
    (scalarInteriorHorizon_pos k) le_rfl Y (X.prefix_data k) (C j i) (X.noise_cap k)
    (hC j i) (X.noise_bound k)
  have hXY := ScalarStoppedPrefixSDE.nested_consistent_of_regular (hB i) ℱ (hBa i) (hind i)
    R hl.ge (D.upper_initial k) (D.lower_initial k) hu.le (E.inside k) (scalarInteriorHorizon_pos k)
    (scalarInteriorHorizon_pos k) le_rfl (X.prefix_data k) Y (X.noise_cap k) (C j i)
    (X.noise_bound k) (hC j i)
  filter_upwards [hYX,hXY,X.path_prefix] with ω hYX hXY hp
  exact ⟨le_antisymm hYX.1 hXY.1, fun t ht => (hXY.2 t ht).symm.trans (hp k t ht).symm⟩

include R hN hC in
/-- The cofinal compact collision-killed measures increase to the actual
lifetime collision-killed measure, on every measurable target set. The same
assertion includes the already-physical paths used in the compact identity. -/
theorem lifetimeCollisionKilledLaw_eq_iSup_of_regular (T : ℝ≥0) :
    let X := fun t ω i => (F i).path t ω
    let ζ := fun i => (F i).lifetime
    let μ := fun j => compactCollisionKilledLaw P (fun t ω i => (S j i).path t ω)
      (E.lower (N+j)) (E.upper (N+j)) (scalarInteriorHorizon (N+j)) T id
    Monotone μ ∧ ∀ U : Set (Fin n → ℝ), MeasurableSet U →
      lifetimeCollisionKilledLaw P X ζ T U = ⨆ j, μ j U := by
  let X := fun t ω i => (F i).path t ω
  let ζ := fun i => (F i).lifetime
  let Y := fun j t ω i => (S j i).path t ω
  let A := fun j => compactVectorSurvival (Y j) (E.lower (N+j)) (E.upper (N+j))
      (scalarInteriorHorizon (N+j)) (fun _ => T)
  let V := fun j => (collisionEvent (Y j) T)ᶜ ∩ A j
  let D := (collisionEvent X T)ᶜ ∩ {ω | ∀ i, (T : WithTop ℝ≥0) < ζ i ω}
  have hClock := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
    collisionStage_path_eq R x N hN F S C hC j i
  have hCons := ae_all_iff.mpr fun i => (F i).consistency_event
  have hEvent : ∀ᵐ ω ∂P,
      (ω ∈ D ↔ ∃ j, ω ∈ V j) ∧ Monotone (fun j => ω ∈ V j) ∧
        ∀ j, ω ∈ V j → Y j T ω = X T ω := by
    filter_upwards [hClock,hCons] with ω hCl hCo
    have hAlive (j : ℕ) : ω ∈ A j ↔ ∀ i, T < (F i).clock (N+j) ω := by
      change (∀ i, T < scalarInteriorExit (S j i).path (E.lower (N+j)) (E.upper (N+j))
        (scalarInteriorHorizon (N+j)) ω) ↔ _
      exact forall_congr' fun i => by rw [(hCl j i).1]
    have hPath (j : ℕ) (hAj : ω ∈ A j) (r : ℝ≥0) (hr : r ≤ T) : Y j r ω = X r ω :=
      funext fun i => (hCl j i).2 r (hr.trans ((hAlive j).mp hAj i).le)
    have hCollision (j : ℕ) (hAj : ω ∈ A j) : ω ∈ collisionEvent (Y j) T ↔ ω ∈ collisionEvent X T := by
      constructor
      · rintro ⟨r,hr,hI⟩
        exact ⟨r,hr,hPath j hAj r hr ▸ hI⟩
      · rintro ⟨r,hr,hI⟩
        exact ⟨r,hr,(hPath j hAj r hr).symm ▸ hI⟩
    refine ⟨?_,?_,fun j hj => hPath j hj.2 T le_rfl⟩
    · constructor
      · rintro ⟨hNC,hLife⟩
        choose m hm using fun i => ((F i).clock_lt_lifetime_coverage ω T).mp (hLife i)
        let j := Finset.univ.sup m
        have haj : ω ∈ A j := (hAlive j).mpr fun i =>
          (hm i).trans_le (hCo i (m i) (N+j)
            ((Finset.le_sup (f := m) (Finset.mem_univ i)).trans (Nat.le_add_left j N))).1
        exact ⟨j,fun h => hNC ((hCollision j haj).mp h),haj⟩
      · rintro ⟨j,hj⟩
        refine ⟨fun h => hj.1 ((hCollision j hj.2).mpr h),fun i => ?_⟩
        exact ((F i).clock_lt_lifetime_coverage ω T).mpr ⟨N+j,(hAlive j).mp hj.2 i⟩
    · intro j k hjk hj
      have hak : ω ∈ A k := (hAlive k).mpr fun i =>
        ((hAlive j).mp hj.2 i).trans_le (hCo i (N+j) (N+k) (Nat.add_le_add_left hjk N)).1
      exact ⟨fun h => hj.1 ((hCollision j hj.2).mpr ((hCollision k hak).mp h)),hak⟩
  have hV (j : ℕ) : MeasurableSet (V j) := by
    have hYa : StronglyAdapted ℱ (Y j) := fun r => by
      let : MeasurableSpace Ω := ℱ r
      exact (Measurable.of_eval fun i => ((S j i).adapted r).measurable).stronglyMeasurable
    have hYc (ω : Ω) : Continuous (fun r => Y j r ω) :=
      continuous_pi fun i => (S j i).continuous_path ω
    have hr : IsStoppingTime ℱ (fun _ : Ω => (T : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
    exact (ℱ.le T _ (measurableSet_collisionEvent ℱ (Y j) hYa hYc T)).compl.inter
      (hr.measurableSpace_le _ (measurableSet_compactVectorSurvival_stopped
        (Y j) hYa hYc (E.lower (N+j)) (E.upper (N+j)) (scalarInteriorHorizon (N+j)) hr))
  have hXm : Measurable (X T) :=
    Measurable.of_eval fun i => (((F i).path_adapted T).mono (ℱ.le T)).measurable
  let μ := fun j => compactCollisionKilledLaw P (Y j)
    (E.lower (N+j)) (E.upper (N+j)) (scalarInteriorHorizon (N+j)) T id
  have hMap (j : ℕ) : μ j = Measure.map (X T) (P.restrict (V j)) := by
    change Measure.map (Y j T) (P.restrict (V j)) = _
    apply Measure.map_congr
    apply (ae_restrict_iff' (hV j)).mpr
    exact hEvent.mono fun _ h => h.2.2 j
  refine ⟨?_,?_⟩
  · intro j k hjk
    change μ j ≤ μ k
    rw [hMap j, hMap k]
    exact Measure.map_mono (Measure.restrict_mono_ae (hEvent.mono fun _ h => h.2.1 hjk)) hXm
  · intro U hU
    change Measure.map (X T) (P.restrict D) U = ⨆ j, μ j U
    have hUnion : D =ᵐ[P] ⋃ j, V j := hEvent.mono fun _ h => propext (h.1.trans mem_iUnion.symm)
    rw [Measure.restrict_congr_set hUnion, Measure.map_apply hXm hU,
      Measure.restrict_apply (hXm hU), inter_iUnion, measure_iUnion_eq_iSup_accumulate]
    apply iSup_congr
    intro j
    rw [hMap j, Measure.map_apply hXm hU, Measure.restrict_apply (hXm hU)]
    apply measure_congr
    filter_upwards [hEvent] with ω hω
    simp only [mem_accumulate, mem_inter_iff]
    exact propext ⟨fun ⟨k,hkj,hU,hVk⟩ => ⟨hU,hω.2.1 hkj hVk⟩,
      fun h => ⟨j,le_rfl,h.1,h.2⟩⟩

end
end InterlacingDiffusions.Stochastic.ScalarStartLaw
