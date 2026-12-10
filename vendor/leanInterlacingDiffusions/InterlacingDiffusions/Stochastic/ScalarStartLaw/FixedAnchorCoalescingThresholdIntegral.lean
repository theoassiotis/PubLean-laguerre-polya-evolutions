module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingThreshold
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The lower-dimensional coalescing rectangle probability integrated
against the actual stopped coordinates and remaining duration. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic

theorem measurableSet_coalescingThresholdEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (F : Ω → Fin n → ℝ) (hF : Measurable F) (v : Fin n → ℝ) :
    MeasurableSet (coalescingThresholdEvent F v) := by
  have he : coalescingThresholdEvent F v = ⋂ i : Fin n, {ω | F ω i ≤ v i} := by
    ext ω
    simp only [coalescingThresholdEvent, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply i).comp hF) measurable_const

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hσb hPaths hVector hNull

/-- The original coalescing rectangle mass on a selected first-collision
branch integrates the lower-dimensional actual coalescing rectangle mass.
The free paths of the surviving labels are restarted from their actual values,
and the remaining duration is the original random one. -/
theorem globalScalarFirstCollision_coalescingThreshold_real_eq_integral
    (g : ℝ → ℝ) (hg : Continuous g) (x : Fin (n+1) → ℝ) (T : ℝ≥0) (p : Fin n)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hClock : r = cappedCollisionTime
      (fun t ω i => transformedGlobalScalarPaths hσ Z g x i t ω) T)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A)
    (hPair : A ⊆ firstCollisionAdjacentEvent (transformedGlobalScalarPaths hσ Z g x) T p)
    (v : Fin (n+1) → ℝ) (hv : v p.castSucc ≤ v p.succ) :
    let X := transformedGlobalScalarPaths hσ Z g x
    P.real (coalescingThresholdEvent (coalescingPaths X T) v ∩ A) =
      ∫ ω in A, P.real (coalescingThresholdEvent
        (coalescingPaths (fun (i : Fin n) t ω' => g ((Z (p.succ.succAbove i)
          ((Z (p.succ.succAbove i) (x (p.succ.succAbove i))).path (r ω) ω)).path t ω'))
          (T-r ω)) (v ∘ p.succ.succAbove)) ∂P := by
  let X := transformedGlobalScalarPaths hσ Z g x
  let e := p.succ.succAbove
  let y (ω : Ω) (i : Fin (n+1)) := (Z i (x i)).path (r ω) ω
  let δ (ω : Ω) := T-r ω
  let R := Measure.map (fun ω => (δ ω, y ω)) (P.restrict A)
  let K : Kernel (ℝ≥0 × (Fin (n+1) → ℝ)) (ℝ≥0 × (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)) :=
    (Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ globalScalarJointContinuousPathKernel hσ Z
  let J (w : ℝ≥0 × (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)) :=
    (w.1, coalescingDeleteReadout g hg p w.2)
  have hJ : Measurable J := measurable_fst.prodMk
    ((measurable_coalescingDeleteReadout g hg p).comp measurable_snd)
  let E := pathTerminalThreshold (v ∘ e)
  have hE : MeasurableSet E := measurableSet_pathTerminalThreshold _
  let f : (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) → ℝ := E.indicator (fun _ => 1)
  let F := f ∘ J
  have hf : Measurable f := measurable_const.indicator hE
  have hF : Measurable F := hf.comp hJ
  have hMass := globalScalarFirstCollision_coalescingThreshold_mass hσ hσb Z hPaths hVector hNull
    g hg x T p hr hClock hA hPair v hv
  change P (coalescingThresholdEvent (coalescingPaths X T) v ∩ A) =
    (R.bind (fun q => Measure.map J (K q))) E at hMass
  have hMapBind : Measure.map J (K ∘ₘ R) = R.bind (fun q => Measure.map J (K q)) :=
    Measure.map_bind K.measurable.aemeasurable hJ.aemeasurable
  have hInt : Integrable F (K ∘ₘ R) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ fun w => by
      by_cases h : J w ∈ E <;> simp [F, f, h])
  have hOuter : Measurable (fun q => ∫ w, F w ∂K q) :=
    hF.stronglyMeasurable.integral_kernel.measurable
  have hR : Measurable (fun ω => (δ ω,y ω)) := by
    have hrm := stopping_time_nnreal_measurable hr
    exact (measurable_const.sub hrm).prodMk (Measurable.of_eval fun i =>
      (measurable_uncurry_of_continuous_of_measurable
        (u := (Z i (x i)).path) (Z i (x i)).continuous_path
        (fun t => (((Z i (x i)).adapted t).mono (ℱ.le t)).measurable)).comp
          (hrm.prodMk measurable_id))
  have hEval (q : ℝ≥0 × (Fin (n+1) → ℝ)) :
      ∫ w, F w ∂K q = P.real (coalescingThresholdEvent
        (coalescingPaths (fun (i : Fin n) t ω => g ((Z (e i) (q.2 (e i))).path t ω)) q.1)
        (v ∘ e)) := by
    let U (i : Fin n) (t : ℝ≥0) (ω : Ω) := g ((Z (e i) (q.2 (e i))).path t ω)
    let D := coalescingThresholdEvent (coalescingPaths U q.1) (v ∘ e)
    have hUc (i : Fin n) (ω : Ω) : Continuous (fun t => U i t ω) :=
      hg.comp ((Z (e i) (q.2 (e i))).continuous_path ω)
    have hUa (i : Fin n) : StronglyAdapted ℱ (U i) :=
      fun t => hg.comp_stronglyMeasurable ((Z (e i) (q.2 (e i))).adapted t)
    have hD : MeasurableSet D := measurableSet_coalescingThresholdEvent _
      (((coalescingPaths_stronglyAdapted ℱ U hUa hUc q.1).mono (ℱ.le q.1)).measurable) _
    have hPoint (ω : Ω) :
        J (q.1, globalScalarJointContinuousPath hσ Z q.2 ω) ∈ E ↔ ω ∈ D := by
      let w := globalScalarJointContinuousPath hσ Z q.2 ω
      have he := coalescingPaths_congr_sample U
        (fun (i : Fin n) s (w' : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) => g (w' (e i) s))
        ω w (fun _ _ => rfl) q.1
      change (∀ i, coalescingPaths (fun (i : Fin n) s W => g (W (e i) s)) q.1 w i ≤ v (e i)) ↔
        ∀ i, coalescingPaths U q.1 ω i ≤ v (e i)
      rw [← he]
    rw [show K q = (Measure.dirac q.1).prod (globalScalarJointContinuousPathKernel hσ Z q.2) by
      simp only [K, Kernel.parallelComp_apply, Kernel.id_apply],
      Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable,
      globalScalarJointContinuousPathKernel_apply]
    have hFc : Measurable (fun w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ => F (q.1,w)) :=
      hF.comp measurable_prodMk_left
    rw [integral_map (globalScalarJointContinuousPath_measurable hσ Z q.2).aemeasurable
      hFc.aestronglyMeasurable, ← integral_indicator_one hD]
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hω : ω ∈ D
    · simp only [F, f, Function.comp_apply, indicator_of_mem hω, indicator_of_mem ((hPoint ω).2 hω), Pi.one_apply]
    · simp only [F, f, Function.comp_apply, indicator_of_notMem hω,
        indicator_of_notMem (fun h => hω ((hPoint ω).1 h))]
  dsimp only
  calc
    _ = ((R.bind (fun q => Measure.map J (K q))) E).toReal := congrArg ENNReal.toReal hMass
    _ = ∫ w, F w ∂(K ∘ₘ R) := by
      rw [← hMapBind]
      change (Measure.map J (K ∘ₘ R)).real E = _
      rw [← integral_indicator_one hE]
      change (∫ w, f w ∂Measure.map J (K ∘ₘ R)) = _
      exact integral_map hJ.aemeasurable hf.aestronglyMeasurable
    _ = ∫ q, (∫ w, F w ∂K q) ∂R := by
      rw [Measure.comp_eq_comp_const_apply]
      rw [Kernel.integral_comp (by simpa only [Measure.comp_eq_comp_const_apply] using hInt)]
      simp only [Kernel.const_apply]
    _ = _ := by
      rw [integral_map hR.aemeasurable hOuter.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω => hEval (δ ω, y ω))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
