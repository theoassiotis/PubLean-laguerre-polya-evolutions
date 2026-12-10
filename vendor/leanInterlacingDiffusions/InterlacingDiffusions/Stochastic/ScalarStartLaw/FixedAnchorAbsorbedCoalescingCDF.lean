module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedCoalescingData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingThresholdIntegral
public import InterlacingDiffusions.Kernel.CoalescingCDFZeroTime

/-! Coalescing rectangles for conservative scalar laws, including compact
absorption with permanent endpoint atoms. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def pathArrayAt {n : ℕ} (w : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ))
    (i : Fin n) : ℝ := w.2 i w.1

private theorem pathArrayAt_measurable {n : ℕ} : Measurable (pathArrayAt (n := n)) :=
  Measurable.of_eval fun i =>
    measurable_uncurry_of_continuous_of_measurable
      (u := fun t (w : Fin n → ContinuousMap ℝ≥0 ℝ) => w i t)
      (fun w => (w i).continuous)
      (fun t => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

section Abstract

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {q : ℝ≥0 → ℝ → Measure ℝ}
    (U : ScalarCoalescingRestartFamily (ι := ι) P ℱ q)
    (hQ₀ : ∀ x, q 0 x = Measure.dirac x)

private theorem integral_terminalCDF_of_kernel [∀ t x, IsProbabilityMeasure (q t x)] {n : ℕ}
    (j : Fin n ↪ ι) (x v : Fin n → ℝ) (t : ℝ≥0) :
    ∫ w, coalescingCDFTerminal v (pathArrayAt (t,w)) ∂U.kernel n j x =
      coalescingCDFDet (fullScalarCDF q t) x v := by
  have hEval : Measurable (fun w : Fin n → ContinuousMap ℝ≥0 ℝ => fun i => w i t) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  change (∫ w, coalescingCDFTerminal v (fun i => w i t) ∂U.kernel n j x) = _
  rw [← integral_map hEval.aemeasurable (measurable_coalescingCDFTerminal v).aestronglyMeasurable,
    U.terminalLaw]
  exact independentTransitionAction_coalescingCDFTerminal q t x v

private theorem integral_survivorCDF_of_kernel {n : ℕ}
    (j : Fin (n+1) ↪ ι) (x v : Fin (n+1) → ℝ) (t : ℝ≥0) (p : Fin n) :
    (∫ w, (pathTerminalThreshold (v ∘ p.succ.succAbove)).indicator (fun _ => (1 : ℝ))
      (t,coalescingDeleteReadout id continuous_id p w) ∂U.kernel (n+1) j x) =
      P.real (coalescingThresholdEvent
        (coalescingPaths (fun i => U.path (j (p.succ.succAbove i)) (x (p.succ.succAbove i))) t)
        (v ∘ p.succ.succAbove)) := by
  let e := p.succ.succAbove
  let K := fun ω i => (⟨fun s => U.path (j i) (x i) s ω,
      U.continuous_path (j i) (x i) ω⟩ : ContinuousMap ℝ≥0 ℝ)
  let X := fun (i : Fin n) => U.path (j (e i)) (x (e i))
  let A := coalescingThresholdEvent (coalescingPaths X t) (v ∘ e)
  let E := pathTerminalThreshold (v ∘ e)
  have hK : Measurable K := Measurable.of_eval fun i =>
    ContinuousMap.measurable_iff_eval.mpr fun s =>
      (((U.adapted (j i) (x i)) s).mono (ℱ.le s)).measurable
  have hE := measurableSet_pathTerminalThreshold (v ∘ e)
  have hTest : Measurable (fun w => E.indicator (fun _ => (1 : ℝ))
      (t,coalescingDeleteReadout id continuous_id p w)) :=
    (measurable_const.indicator hE).comp
      (measurable_const.prodMk (measurable_coalescingDeleteReadout id continuous_id p))
  have hA : MeasurableSet A := measurableSet_coalescingThresholdEvent _
    (((coalescingPaths_stronglyAdapted ℱ X
      (fun i => U.adapted (j (e i)) (x (e i)))
      (fun i => U.continuous_path (j (e i)) (x (e i))) t).mono (ℱ.le t)).measurable) _
  rw [U.pathLaw]
  change (∫ w, E.indicator (fun _ => (1 : ℝ))
    (t,coalescingDeleteReadout id continuous_id p w) ∂Measure.map K P) = P.real A
  rw [integral_map hK.aemeasurable hTest.aestronglyMeasurable, ← integral_indicator_one hA]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hh : (t,coalescingDeleteReadout id continuous_id p (K ω)) ∈ E ↔ ω ∈ A := by
    have he := coalescingPaths_congr_sample X
      (fun (i : Fin n) s (w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) => w (e i) s)
      ω (K ω) (fun _ _ => rfl) t
    change (∀ i, coalescingPaths (fun (i : Fin n) s (w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) =>
      w (e i) s) t (K ω) i ≤ v (e i)) ↔ ∀ i, coalescingPaths X t ω i ≤ v (e i)
    rw [← he]
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem ((hh).2 hω), indicator_of_mem hω]
    rfl
  · rw [indicator_of_notMem (fun h => hω ((hh).1 h)), indicator_of_notMem hω]

variable [IsProbabilityMeasure P] [∀ t x, IsProbabilityMeasure (q t x)]

include hQ₀ in
/-- Full ordered CDF identification from actual independent scalar terminal
laws and whole-path restart at the collision clock. This statement includes
atoms and requires no joint density, derivative or smoothing of thresholds. -/
theorem coalescingCDFDet_eq_coalescingThreshold_of_jointRestart :
    ∀ n (j : Fin n ↪ ι) (x v : Fin n → ℝ) (T : ℝ≥0), Monotone x → Monotone v →
      coalescingCDFDet (fullScalarCDF q T) x v =
        P.real (coalescingThresholdEvent
          (coalescingPaths (fun i => U.path (j i) (x i)) T) v) := by
  classical
  have hCDF₀ : fullScalarCDF q 0 = zeroTimeCDF := by
    funext x y
    rw [fullScalarCDF, hQ₀, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : x ≤ y <;> simp [h, zeroTimeCDF]
  intro n
  induction n with
  | zero =>
    intro j x v T hx hv
    simp [coalescingCDFDet, coalescingThresholdEvent]
  | succ n ih =>
    intro j x v T hx hv
    let X := fun (i : Fin (n+1)) => U.path (j i) (x i)
    let V (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := X i t ω
    have hXc (i : Fin (n+1)) (ω : Ω) : Continuous (fun t => X i t ω) :=
      U.continuous_path (j i) (x i) ω
    have hXa (i : Fin (n+1)) : StronglyAdapted ℱ (X i) := U.adapted (j i) (x i)
    have hXinit (ω : Ω) : Monotone (fun i => X i 0 ω) := by
      simpa only [X, U.initial] using hx
    have hVa : StronglyAdapted ℱ V := by
      intro t
      let : MeasurableSpace Ω := ℱ t
      exact (Measurable.of_eval fun i => (hXa i t).measurable).stronglyMeasurable
    have hVc (ω : Ω) : Continuous (fun t => V t ω) :=
      continuous_pi fun i => hXc i ω
    let r := cappedCollisionTime V T
    have hr := cappedCollisionTime_isStoppingTime ℱ V hVa hVc T
    have hCap : ∀ ω, r ω ≤ T := cappedCollisionTime_le V T
    let W (ω : Ω) (i : Fin (n+1)) := continuousFuturePath (X i) (hXc i) r ω
    let Ψ (ω : Ω) := coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v
    let d (p : ℝ≥0 × (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)) := coalescingCDFTerminal v (pathArrayAt p)
    have hd : Measurable d := (measurable_coalescingCDFTerminal v).comp pathArrayAt_measurable
    have hdBound p : ‖d p‖ ≤ ((n+1).factorial : ℝ) := norm_coalescingCDFTerminal_le v _
    have hrm := stopping_time_nnreal_measurable hr
    have hVm : Measurable (uncurry V) :=
      measurable_uncurry_of_continuous_of_measurable hVc
        (fun t => ((hVa t).mono (ℱ.le t)).measurable)
    have hVR : Measurable (fun ω => V (r ω) ω) :=
      hVm.comp (hrm.prodMk measurable_id)
    have hΨ : Measurable Ψ := by
      have hδ : Measurable (fun ω => T-r ω) := measurable_const.sub hrm
      have h := (U.measurable_integral_path_test j d hd).comp (hδ.prodMk hVR)
      change Measurable (fun ω => ∫ w, d (T-r ω,w) ∂U.kernel (n+1) j (V (r ω) ω)) at h
      simpa only [d, Ψ, integral_terminalCDF_of_kernel U j] using h
    have hNorm (ω : Ω) : ‖Ψ ω‖ ≤ ((n+1).factorial : ℝ) := by
      change ‖coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v‖ ≤ _
      rw [← independentTransitionAction_coalescingCDFTerminal]
      change ‖∫ z, coalescingCDFTerminal v z ∂Measure.pi (fun i => q (T-r ω) (V (r ω) ω i))‖ ≤ _
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
        (μ := Measure.pi (fun i => q (T-r ω) (V (r ω) ω i)))
        (ae_of_all _ (norm_coalescingCDFTerminal_le v))
    have hIntΨ : Integrable Ψ P :=
      (integrable_const ((n+1).factorial : ℝ)).mono' hΨ.aestronglyMeasurable (ae_of_all _ hNorm)
    have hT : (∫ ω, d (T-r ω,W ω) ∂P) = ∫ ω, Ψ ω ∂P := by
      have hh := U.integral_stopped_path_test j x hr T hCap (A := univ) MeasurableSet.univ d hd _ hdBound
      simpa only [Measure.restrict_univ, d, integral_terminalCDF_of_kernel U j, Ψ, W] using hh
    have hInit : coalescingCDFDet (fullScalarCDF q T) x v =
        ∫ ω, coalescingCDFTerminal v (V T ω) ∂P := by
      let K := fun ω i => (⟨fun s => X i s ω, hXc i ω⟩ : ContinuousMap ℝ≥0 ℝ)
      have hK : Measurable K := Measurable.of_eval fun i =>
        ContinuousMap.measurable_iff_eval.mpr fun s => ((hXa i s).mono (ℱ.le s)).measurable
      have hTest : Measurable (fun w => d (T,w)) := hd.comp measurable_prodMk_left
      rw [← integral_terminalCDF_of_kernel U j x v T, U.pathLaw,
        integral_map hK.aemeasurable hTest.aestronglyMeasurable]
      rfl
    have hEq : coalescingCDFDet (fullScalarCDF q T) x v = ∫ ω, Ψ ω ∂P := by
      rw [hInit, ← hT]
      apply integral_congr_ae
      filter_upwards [] with ω
      have hsum : r ω+(T-r ω) = T := add_tsub_cancel_of_le (hCap ω)
      change coalescingCDFTerminal v (V T ω) = coalescingCDFTerminal v (V (r ω+(T-r ω)) ω)
      rw [hsum]
    let D := coalescingThresholdEvent (coalescingPaths X T) v
    let I := D.indicator (fun _ => (1 : ℝ))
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
      have he : coalescingPaths X T ω = V T ω :=
        coalescingPaths_eq_free_through_cappedCollisionTime X T T ω hrT.ge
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
      let E' := pathTerminalThreshold (v ∘ e)
      let d' (p' : ℝ≥0 × (Fin (n+1) → ContinuousMap ℝ≥0 ℝ)) :=
        E'.indicator (fun _ => (1 : ℝ)) (p'.1,coalescingDeleteReadout id continuous_id p p'.2)
      have hd' : Measurable d' :=
        (measurable_const.indicator (measurableSet_pathTerminalThreshold _)).comp
          (measurable_fst.prodMk ((measurable_coalescingDeleteReadout id continuous_id p).comp measurable_snd))
      have hdb' p' : ‖d' p'‖ ≤ 1 := by
        by_cases h : (p'.1,coalescingDeleteReadout id continuous_id p p'.2) ∈ E' <;> simp [d',h]
      have hLaw := U.integral_stopped_path_test j x hr T hCap (hA p) d' hd' 1 hdb'
      calc
        _ = ∫ ω in A p, (∫ w, d' (T-r ω,w) ∂U.kernel (n+1) j (V (r ω) ω)) ∂P := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (hAm p)] with ω hω
          have hPair : V (r ω) ω p.castSucc = V (r ω) ω p.succ := hω.1
          change coalescingCDFDet (fullScalarCDF q (T-r ω)) (V (r ω) ω) v = _
          rw [coalescingCDFDet_adjacent_collision (fullScalarCDF q (T-r ω)) _ v p hPair]
          exact (ih j' (V (r ω) ω ∘ e) (v ∘ e) (T-r ω)
            ((hOrd ω).comp e.monotone) (hv.comp e.monotone)).trans
            (integral_survivorCDF_of_kernel U j (V (r ω) ω) v (T-r ω) p).symm
        _ = ∫ ω in A p, d' (T-r ω,W ω) ∂P := hLaw.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (hAm p)] with ω hω
          let t := T-r ω
          have hs : r ω+t = T := add_tsub_cancel_of_le (hCap ω)
          let X' := fun (i : Fin n) (s : ℝ≥0) (ω' : Ω) => X (e i) (r ω+s) ω'
          have hRead := coalescingPaths_congr_sample X'
              (fun (i : Fin n) s (w : Fin (n+1) → ContinuousMap ℝ≥0 ℝ) => w (e i) s)
              ω (W ω) (fun _ _ => rfl) t
          have hRec := coalescingPaths_restart_first_collision_threshold_iff X T t ω p
            hω.1 v (hv Fin.castSucc_lt_succ.le)
          change (∀ i, coalescingPaths X (r ω+t) ω i ≤ v i) ↔
              ∀ i, coalescingPaths X' t ω i ≤ v (e i) at hRec
          rw [hs,hRead] at hRec
          have he : (t,coalescingDeleteReadout id continuous_id p (W ω)) ∈ E' ↔ ω ∈ D :=
            hRec.symm
          change E'.indicator (fun _ => (1 : ℝ)) (t,coalescingDeleteReadout id continuous_id p (W ω)) =
            D.indicator (fun _ => 1) ω
          by_cases hT' : ω ∈ D
          · rw [indicator_of_mem (he.2 hT'),indicator_of_mem hT']
          · rw [indicator_of_notMem (fun h => hT' (he.1 h)),indicator_of_notMem hT']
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

end Abstract

/-- The actual conservative compact absorbed scalar laws produce the exact
corrected CDF of their coalescing paths, including endpoint atoms and hits
at the terminal observation. -/
theorem coalescingCDFDet_eq_compactAbsorbedScale
    {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (l u : ℝ) (i₀ : ι) {n : ℕ} (j : Fin n ↪ ι)
    (x v : Fin n → ℝ) (t : ℝ≥0) (hx : Monotone x) (hv : Monotone v) :
    coalescingCDFDet (fullScalarCDF (globalScalarAbsorbedFullLaw hσ Z l u i₀) t) x v =
      P.real (coalescingThresholdEvent
        (coalescingPaths (fun i => globalScalarAbsorbedPath hσ Z l u (j i) (x i)) t) v) :=
  coalescingCDFDet_eq_coalescingThreshold_of_jointRestart
    (globalScalarAbsorbedCoalescingRestartFamily hσ Z l u hσb hPaths hVector hNull i₀)
    (globalScalarAbsorbedFullLaw_zero hσ Z l u i₀) n j x v t hx hv

end InterlacingDiffusions.Stochastic.ScalarStartLaw
