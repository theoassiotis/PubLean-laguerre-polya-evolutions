module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStoppedParameterLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingReadout

/-! Probabilistic restart and deletion of the actual priority system at its
first free collision, with arbitrary stopped-past readout parameters. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ)
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)

/-- Free physical coordinates formed by a common continuous observable of
the actual scale coordinates. With the inverse scale extension, these are
the literal paths of the compact physical prefixes. -/
def transformedGlobalScalarPaths (g : ℝ → ℝ) (x : Fin (n+1) → ℝ)
    (i : Fin (n+1)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  g ((Z i (x i)).path t ω)

theorem transformedGlobalScalarPaths_adapted (g : ℝ → ℝ) (hg : Continuous g)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    StronglyAdapted ℱ (transformedGlobalScalarPaths hσ Z g x i) :=
  fun t => hg.comp_stronglyMeasurable ((Z i (x i)).adapted t)

theorem transformedGlobalScalarPaths_continuous (g : ℝ → ℝ) (hg : Continuous g)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (ω : Ω) :
    Continuous (fun t => transformedGlobalScalarPaths hσ Z g x i t ω) :=
  hg.comp ((Z i (x i)).continuous_path ω)

/-- The literal capped first collision of the transformed free coordinates
is a stopping time on the original common filtration. -/
theorem transformedGlobalScalarPaths_firstCollision_isStoppingTime
    (g : ℝ → ℝ) (hg : Continuous g) (x : Fin (n+1) → ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (cappedCollisionTime
      (fun t ω i => transformedGlobalScalarPaths hσ Z g x i t ω) T ω : WithTop ℝ≥0)) := by
  have ha : ∀ i, StronglyAdapted ℱ (transformedGlobalScalarPaths hσ Z g x i) :=
    transformedGlobalScalarPaths_adapted hσ Z g hg x
  have hZa : StronglyAdapted ℱ (fun t ω i => transformedGlobalScalarPaths hσ Z g x i t ω) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval (fun i => (ha i t).measurable)).stronglyMeasurable
  exact cappedCollisionTime_isStoppingTime ℱ _ hZa
    (fun ω => continuous_pi fun i => transformedGlobalScalarPaths_continuous hσ Z g hg x i ω) T

variable (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hσb hPaths hVector hNull

/-- On a stopped-measurable branch where the selected adjacent pair has
collided, the surviving priority paths are the lower-dimensional coalescing
readout of the actual independent restart. The full continuous future paths
and any retained stopped parameter are identified jointly. -/
theorem globalScalarFirstCollision_coalescingSurvivor_law
    {H : Type*} [MeasurableSpace H]
    (g : ℝ → ℝ) (hg : Continuous g) (x : Fin (n+1) → ℝ) (T : ℝ≥0) (p : Fin n)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hClock : r = cappedCollisionTime
      (fun t ω i => transformedGlobalScalarPaths hσ Z g x i t ω) T)
    (v : Ω → H) (hv : Measurable[hr.measurableSpace] v)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A)
    (hPair : A ⊆ firstCollisionAdjacentEvent (transformedGlobalScalarPaths hσ Z g x) T p) :
    let X := transformedGlobalScalarPaths hσ Z g x
    Measure.map (fun ω => (v ω, coalescingStoppedSurvivorPath X
      (transformedGlobalScalarPaths_continuous hσ Z g hg x) r p ω)) (P.restrict A) =
      (Measure.map (fun ω => (v ω, fun i => (Z i (x i)).path (r ω) ω)) (P.restrict A)).bind
        (fun q => Measure.map (fun w => (w.1, coalescingDeleteReadout g hg p w.2))
          (((Kernel.id : Kernel H H) ∥ₖ globalScalarJointContinuousPathKernel hσ Z) q)) := by
  let X := transformedGlobalScalarPaths hσ Z g x
  let W := globalScalarStoppedFuturePath hσ Z x r
  let G (w : H × (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)) :=
    (w.1, coalescingDeleteReadout g hg p w.2)
  have hG : Measurable G := measurable_fst.prodMk
    ((measurable_coalescingDeleteReadout g hg p).comp measurable_snd)
  have hW : Measurable (fun ω => (v ω,W ω)) :=
    (hv.mono hr.measurableSpace_le le_rfl).prodMk (globalScalarStoppedFuturePath_measurable hσ Z x hr)
  have hBound : ∀ᵐ ω ∂P, r ω ≤ T := by
    rw [hClock]
    exact ae_of_all _ (cappedCollisionTime_le _ T)
  have hRestart := globalScalarStoppedFuturePath_parameter_law hσ Z hσb hPaths hVector hNull
    x hr T hBound v hv hA
  have hMaps : (fun ω => (v ω, coalescingStoppedSurvivorPath X
      (transformedGlobalScalarPaths_continuous hσ Z g hg x) r p ω)) =ᵐ[P.restrict A]
      G ∘ (fun ω => (v ω, W ω)) := by
    filter_upwards [ae_restrict_mem (hr.measurableSpace_le A hA)] with ω hω
    refine Prod.ext ?_ ?_
    · rfl
    ext i t
    have hd := coalescingPaths_restart_delete_first_collision X T t ω p (hPair hω)
    let X' : Fin n → ℝ≥0 → Ω → ℝ := fun j s ω' => X (p.succ.succAbove j) (r ω+s) ω'
    have hd' : coalescingPaths X (r ω+t) ω ∘ p.succ.succAbove = coalescingPaths X' t ω := by
      change _ = coalescingPaths (fun j s ω' => X (p.succ.succAbove j) (r ω+s) ω') t ω
      rw [hClock]
      exact hd
    have hm := coalescingPaths_congr_sample X'
      (fun (j : Fin n) s (w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) =>
        g (w (p.succ.succAbove j) s)) ω (W ω) (fun _ _ => rfl) t
    exact congrFun (hd'.trans hm) i
  dsimp only
  rw [Measure.map_congr hMaps, ← Measure.map_map hG hW, hRestart,
    Measure.map_bind ((Kernel.id : Kernel H H) ∥ₖ
      globalScalarJointContinuousPathKernel hσ Z).measurable.aemeasurable hG.aemeasurable]

/-- Evaluate a measurable event of the surviving paths and retained past
on the actual first-collision branch. -/
theorem globalScalarFirstCollision_coalescingSurvivor_event_mass
    {H : Type*} [MeasurableSpace H]
    (g : ℝ → ℝ) (hg : Continuous g) (x : Fin (n+1) → ℝ) (T : ℝ≥0) (p : Fin n)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hClock : r = cappedCollisionTime
      (fun t ω i => transformedGlobalScalarPaths hσ Z g x i t ω) T)
    (v : Ω → H) (hv : Measurable[hr.measurableSpace] v)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A)
    (hPair : A ⊆ firstCollisionAdjacentEvent (transformedGlobalScalarPaths hσ Z g x) T p)
    (E : Set (H × (Fin n → ContinuousMap ℝ≥0 ℝ))) (hE : MeasurableSet E) :
    let X := transformedGlobalScalarPaths hσ Z g x
    P ({ω | (v ω, coalescingStoppedSurvivorPath X
      (transformedGlobalScalarPaths_continuous hσ Z g hg x) r p ω) ∈ E} ∩ A) =
      ((Measure.map (fun ω => (v ω, fun i => (Z i (x i)).path (r ω) ω)) (P.restrict A)).bind
        (fun q => Measure.map (fun w => (w.1, coalescingDeleteReadout g hg p w.2))
          (((Kernel.id : Kernel H H) ∥ₖ globalScalarJointContinuousPathKernel hσ Z) q))) E := by
  have hLaw := globalScalarFirstCollision_coalescingSurvivor_law
    hσ Z hσb hPaths hVector hNull g hg x T p hr hClock v hv hA hPair
  have hm := measurable_coalescingStoppedSurvivorPath
    (transformedGlobalScalarPaths hσ Z g x)
    (transformedGlobalScalarPaths_continuous hσ Z g hg x)
    (fun i t => (((transformedGlobalScalarPaths_adapted hσ Z g hg x i) t).mono
      (ℱ.le t)).measurable) (stopping_time_nnreal_measurable hr) p
  have hh := congrArg (fun μ : Measure (H × (Fin n → ContinuousMap ℝ≥0 ℝ)) => μ E) hLaw
  have hMap := (hv.mono hr.measurableSpace_le le_rfl).prodMk hm
  rw [Measure.map_apply hMap hE, Measure.restrict_apply (hMap hE)] at hh
  exact hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw
