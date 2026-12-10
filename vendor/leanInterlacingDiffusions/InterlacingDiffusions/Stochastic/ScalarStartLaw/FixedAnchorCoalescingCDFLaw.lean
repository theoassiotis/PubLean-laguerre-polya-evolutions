module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorJointTerminal
public import InterlacingDiffusions.Kernel.CoalescingCDFZeroTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingThresholdIntegral

/-! Exact full-law coalescing CDF identification for the actual global scale
solutions. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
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
  (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t x, IsProbabilityMeasure (q t x)]
  (hQ : ∀ i x t, Measure.map ((Z i x).path t) P = q t x)
  (hQ₀ : ∀ x, q 0 x = Measure.dirac x)

include hσ hσb Z hPaths hVector hNull hQ hQ₀

/-- The corrected determinant is the exact coalescing rectangle probability
for the actual global scale coordinates. The proof uses independent future
paths at the actual first free collision, with recursively deleted labels.
Repeated initial points and simultaneous first collisions are allowed. -/
theorem coalescingCDFDet_eq_globalScale_coalescingThreshold :
    ∀ n (j : Fin n ↪ ι) (x v : Fin n → ℝ) (T : ℝ≥0), Monotone x → Monotone v →
      coalescingCDFDet (fullScalarCDF q T) x v =
        P.real (coalescingThresholdEvent
          (coalescingPaths (fun i t ω => (Z (j i) (x i)).path t ω) T) v) := by
  classical
  have hCDF₀ : fullScalarCDF q 0 = zeroTimeCDF := by
    funext x y
    rw [fullScalarCDF, hQ₀, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : x ≤ y
    · simp [h, zeroTimeCDF]
    · simp [h, zeroTimeCDF]
  intro n
  induction n with
  | zero =>
    intro j x v T hx hv
    simp [coalescingCDFDet, coalescingThresholdEvent]
  | succ n ih =>
    intro j x v T hx hv
    let Y (i : Fin (n+1)) (z : ℝ) := Z (j i) z
    let X (i : Fin (n+1)) (t : ℝ≥0) (ω : Ω) := (Y i (x i)).path t ω
    let V (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := X i t ω
    have hYPaths : iIndepFun (fun i ω t => B (j i) t ω) P :=
      hPaths.precomp j.injective
    have hYVector (s t : ℝ≥0) (hst : s ≤ t) :
        Indep (MeasurableSpace.comap (fun ω i => B (j i) t ω - B (j i) s ω)
          inferInstance) (ℱ s) P := by
      apply indep_of_indep_of_le_left (hVector s t hst)
      exact MeasurableSpace.comap_le_comap_of_eq_comp (fun z : ι → ℝ => fun i => z (j i))
        (Measurable.of_eval fun i => measurable_pi_apply (j i)) rfl
    have hYQ : ∀ i z t, Measure.map ((Y i z).path t) P = q t z :=
      fun i z t => hQ (j i) z t
    have hXc (i : Fin (n+1)) (ω : Ω) : Continuous (fun t => X i t ω) :=
      (Y i (x i)).continuous_path ω
    have hXinit (ω : Ω) : Monotone (fun i => X i 0 ω) := by
      simp only [X, GlobalScalarSolution.initial]
      exact hx
    have hVa : StronglyAdapted ℱ V := by
      intro t
      let : MeasurableSpace Ω := ℱ t
      exact (Measurable.of_eval fun i => ((Y i (x i)).adapted t).measurable).stronglyMeasurable
    have hVc (ω : Ω) : Continuous (fun t => V t ω) :=
      continuous_pi fun i => hXc i ω
    let r := cappedCollisionTime V T
    have hr := cappedCollisionTime_isStoppingTime ℱ V hVa hVc T
    have hCap : ∀ ω, r ω ≤ T := cappedCollisionTime_le V T
    let G := coalescingCDFTerminal v
    have hG : Measurable G := measurable_coalescingCDFTerminal v
    have hMap := globalScalarJointContinuousPathKernel_map_eval hσ hσb Y hYPaths q hYQ x T
    have hEval : Measurable (fun w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ => fun i => w i T) :=
      Measurable.of_eval fun i => (ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)
    rw [globalScalarJointContinuousPathKernel_apply, Measure.map_map hEval
      (globalScalarJointContinuousPath_measurable hσ Y x)] at hMap
    change Measure.map (V T) P = Measure.pi (fun i => q T (x i)) at hMap
    have hInit : (∫ ω, G (V T ω) ∂P) = coalescingCDFDet (fullScalarCDF q T) x v := by
      rw [← integral_map ((hVa T).mono (ℱ.le T)).measurable.aemeasurable
        hG.aestronglyMeasurable, hMap]
      exact independentTransitionAction_coalescingCDFTerminal q T x v
    have hRestart := integral_globalScalarAtTerminal_eq_stopped_independentAction
      hσ hσb Y hYPaths hYVector hNull q hYQ x hr T hCap G hG _ (norm_coalescingCDFTerminal_le v)
      (A := univ) MeasurableSet.univ
    have hEq : coalescingCDFDet (fullScalarCDF q T) x v =
        ∫ ω, coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v ∂P := by
      rw [← hInit]
      simpa only [Measure.restrict_univ, independentTransitionAction_coalescingCDFTerminal, G]
        using hRestart
    let Ψ (ω : Ω) := coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v
    let D := coalescingThresholdEvent (coalescingPaths X T) v
    let I := D.indicator (fun _ => (1 : ℝ))
    have hrm := stopping_time_nnreal_measurable hr
    have hVm : Measurable (Function.uncurry V) :=
      measurable_uncurry_of_continuous_of_measurable hVc
        (fun t => ((hVa t).mono (ℱ.le t)).measurable)
    have hVR : Measurable (fun ω => V (r ω) ω) :=
      hVm.comp (hrm.prodMk measurable_id)
    have hΨ : Measurable Ψ := by
      have hd : Measurable (fun ω => T-r ω) := measurable_const.sub hrm
      have h := (measurable_independentTransitionAction_of_globalScalar hσ hσb Y hYPaths
        q hYQ G hG).comp (hd.prodMk hVR)
      change Measurable (fun ω => independentTransitionAction q (T-r ω) G (V (r ω) ω)) at h
      simpa only [G, independentTransitionAction_coalescingCDFTerminal, Ψ] using h
    have hNorm (ω : Ω) : ‖Ψ ω‖ ≤ ((n+1).factorial : ℝ) := by
      change ‖coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v‖ ≤ _
      rw [← independentTransitionAction_coalescingCDFTerminal]
      change ‖∫ z, G z ∂Measure.pi (fun i => q (T-r ω) (V (r ω) ω i))‖ ≤ _
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
        (μ := Measure.pi (fun i => q (T-r ω) (V (r ω) ω i)))
        (ae_of_all _ (norm_coalescingCDFTerminal_le v))
    have hIntΨ : Integrable Ψ P :=
      (integrable_const ((n+1).factorial : ℝ)).mono' hΨ.aestronglyMeasurable (ae_of_all _ hNorm)
    have hXa (i : Fin (n+1)) : StronglyAdapted ℱ (X i) := (Y i (x i)).adapted
    have hD : MeasurableSet D := measurableSet_coalescingThresholdEvent _
      (((coalescingPaths_stronglyAdapted ℱ X hXa hXc T).mono (ℱ.le T)).measurable) v
    have hIntI : Integrable I P := (integrable_const (1 : ℝ)).indicator hD
    let E := collisionEvent V T
    let A := fun p : Fin n => firstCollisionPairEvent X T p
    have hE : MeasurableSet E := ℱ.le T _ (measurableSet_collisionEvent ℱ V hVa hVc T)
    have hA : ∀ p, MeasurableSet[hr.measurableSpace] (A p) := fun p =>
      measurableSet_firstCollisionPairEvent_stopped ℱ X hXa hXc T p hr
    have hAm (p : Fin n) : MeasurableSet (A p) := hr.measurableSpace_le _ (hA p)
    have hPart : E = ⋃ p, A p := by
      ext ω
      constructor
      · intro hω
        obtain ⟨p, hp, _⟩ := (collisionEvent_iff_exists_unique_firstCollisionPairEvent
          X hXc T ω (hXinit ω)).1 hω
        exact mem_iUnion.mpr ⟨p,hp⟩
      · intro hω
        obtain ⟨p,hp⟩ := mem_iUnion.mp hω
        exact firstCollisionAdjacentEvent_subset_collisionEvent X T p hp.1
    have hDis : Pairwise (Disjoint on A) := by
      intro i j hij
      apply disjoint_left.mpr
      intro ω hi hj
      exact hij (firstCollisionPairEvent_unique X T ω i j hi hj)
    have hOrd (ω : Ω) : Monotone (V (r ω) ω) := by
      have h := coalescingPaths_monotone X hXc ω (hXinit ω) (r ω)
      rw [show r ω = cappedCollisionTime (fun t ω i => X i t ω) T ω from rfl,
        coalescingPaths_at_first_collision] at h
      exact h
    have hNo : (∫ ω in Eᶜ, Ψ ω ∂P) = ∫ ω in Eᶜ, I ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hE.compl] with ω hω
      have hrT : r ω = T := cappedCollisionTime_eq_terminal_of_no_collision V T ω (hVc ω) hω
      have he : coalescingPaths X T ω = V T ω := by
        apply coalescingPaths_eq_free_through_cappedCollisionTime X T T ω
        exact hrT.ge
      have hOrdT : Monotone (V T ω) := hrT ▸ hOrd ω
      rw [show Ψ ω = coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v from rfl,
        hrT, tsub_self, hCDF₀, coalescingCDFDet_zeroTime_eq_indicator _ _ hOrdT hv]
      change _ = (coalescingThresholdEvent (coalescingPaths X T) v).indicator (fun _ => 1) ω
      rw [Set.indicator_apply]
      simp only [coalescingThresholdEvent, mem_ofPred_eq, he]
    have hBranch (p : Fin n) :
        (∫ ω in A p, Ψ ω ∂P) = ∫ ω in A p, I ω ∂P := by
      let e := Fin.succAboveOrderEmb p.succ
      let j' := e.toEmbedding.trans j
      let pSmall (ω : Ω) :=
        P.real (coalescingThresholdEvent
          (coalescingPaths
            (fun (i : Fin n) t ω' => (Y (e i) (V (r ω) ω (e i))).path t ω') (T-r ω))
          (v ∘ e))
      have hLaw := globalScalarFirstCollision_coalescingThreshold_real_eq_integral
        hσ hσb Y hYPaths hYVector hNull id continuous_id x T p hr rfl (hA p)
        (fun _ hω => hω.1) v (hv Fin.castSucc_lt_succ.le)
      have hL : P.real (D ∩ A p) = ∫ ω in A p, pSmall ω ∂P := hLaw
      calc
        _ = ∫ ω in A p, pSmall ω ∂P := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (hAm p)] with ω hω
          have hPair : V (r ω) ω p.castSucc = V (r ω) ω p.succ := hω.1
          change coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v = pSmall ω
          rw [coalescingCDFDet_adjacent_collision (fullScalarCDF q (T-r ω)) _ v p hPair]
          exact ih j' (V (r ω) ω ∘ e) (v ∘ e) (T-r ω)
            ((hOrd ω).comp e.monotone) (hv.comp e.monotone)
        _ = P.real (D ∩ A p) := hL.symm
        _ = _ := by
          rw [show I = D.indicator 1 from rfl, integral_indicator_one hD]
          change (P (D ∩ A p)).toReal = ((P.restrict (A p)) D).toReal
          rw [Measure.restrict_apply hD]
    rw [hEq]
    change (∫ ω, Ψ ω ∂P) = P.real D
    rw [← integral_indicator_one hD]
    change (∫ ω, Ψ ω ∂P) = ∫ ω, I ω ∂P
    calc
      _ = (∑ p, ∫ ω in A p, Ψ ω ∂P) + ∫ ω in Eᶜ, Ψ ω ∂P := by
        rw [← integral_add_compl hE hIntΨ, hPart,
          integral_iUnion_fintype hAm hDis (fun _ => hIntΨ.integrableOn)]
      _ = (∑ p, ∫ ω in A p, I ω ∂P) + ∫ ω in Eᶜ, I ω ∂P := by simp_rw [hBranch,hNo]
      _ = _ := by
        rw [← integral_add_compl hE hIntI, hPart,
          integral_iUnion_fintype hAm hDis (fun _ => hIntI.integrableOn)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
