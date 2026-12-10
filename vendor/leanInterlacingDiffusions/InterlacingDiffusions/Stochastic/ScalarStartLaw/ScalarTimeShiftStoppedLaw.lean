module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GlobalRestartLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppedStart

/-! Whole-path laws at finite stopping clocks. Initially measurable gates
remove the square-integrability requirement on the stopped state. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))

include hσb

/-- The exact path-law mixture holds on every initially measurable event
for an actual random-initial scalar solution, with no start moment premise. -/
theorem randomInitialScalarSolution_pathLaw_eq_bind_of_initial
    (Z : ∀ x, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    {η : Ω → ℝ} (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσ.continuous η)
    (hIndependent : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) (ℱ 0) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    Measure.map (fun ω t => Y.path t ω) (P.restrict A) =
      (Measure.map η (P.restrict A)).bind (fun x => Measure.map (fun ω t => (Z x).path t ω) P) := by
  classical
  let D (n : ℕ) := {ω | ‖η ω‖ ≤ (n : ℝ)}
  let E (n : ℕ) := A ∩ D n
  let K (x : ℝ) := Measure.map (fun ω t => (Z x).path t ω) P
  let F (ω : Ω) (t : ℝ≥0) := Y.path t ω
  have hKm : Measurable K := measurable_globalScalarSolution_pathLaw hσ Z
  have hFm : Measurable F :=
    Measurable.of_eval fun t => ((Y.adapted t).mono (ℱ.le t)).measurable
  have hηm : Measurable η := (Y.initial_stronglyMeasurable.mono (ℱ.le 0)).measurable
  have hNorm : Measurable[ℱ 0] (fun ω => ‖η ω‖) :=
    (continuous_norm.comp_stronglyMeasurable Y.initial_stronglyMeasurable).measurable
  have hD (n : ℕ) : MeasurableSet[ℱ 0] (D n) := hNorm measurableSet_Iic
  have hE (n : ℕ) : MeasurableSet[ℱ 0] (E n) := hA.inter (hD n)
  have hUnion : (⋃ n, E n) = A := by
    ext ω
    simp only [mem_iUnion, E, mem_inter_iff, D, mem_ofPred_eq]
    constructor
    · rintro ⟨_,hω,_⟩
      exact hω
    · intro hω
      obtain ⟨n,hn⟩ := exists_nat_ge ‖η ω‖
      exact ⟨n,hω,hn⟩
  have hDirected : Directed (· ⊆ ·) E := by
    apply Monotone.directed_le
    intro m n hmn ω hω
    have h : ‖η ω‖ ≤ (m : ℝ) := hω.2
    exact ⟨hω.1, h.trans (by exact_mod_cast hmn)⟩
  have hPiece (n : ℕ) : Measure.map F (P.restrict (E n)) =
      (Measure.map η (P.restrict (E n))).bind K := by
    let W := Y.piecewise (globalScalarSolution_toRandomInitial (Z 0)) (hD n)
    have hW2 : MemLp ((D n).piecewise η (fun _ => 0)) 2 P := by
      refine MemLp.of_bound
        (W.initial_stronglyMeasurable.mono (ℱ.le 0)).aestronglyMeasurable (n : ℝ) ?_
      exact Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ D n
        · simpa only [piecewise_eq_of_mem _ _ _ hω] using (show ‖η ω‖ ≤ (n : ℝ) from hω)
        · simp only [piecewise_eq_of_notMem _ _ _ hω,norm_zero,Nat.cast_nonneg]
    have hW := randomInitialScalarSolution_pathLaw_eq_bind hσ hσb Z W hW2 hIndependent (hE n)
    have hae := ae_restrict_mem (μ := P) (ℱ.le 0 (E n) (hE n))
    have hPath : (fun ω t => W.path t ω) =ᵐ[P.restrict (E n)] F := by
      filter_upwards [hae] with ω hω
      funext t
      rw [RandomInitialScalarSolution.piecewise_path, piecewise_eq_of_mem _ _ _ hω.2]
    have hStart : (D n).piecewise η (fun _ => 0) =ᵐ[P.restrict (E n)] η :=
      hae.mono fun _ hω => piecewise_eq_of_mem _ _ _ hω.2
    simpa only [Measure.map_congr hPath, Measure.map_congr hStart] using hW
  change Measure.map F (P.restrict A) = (Measure.map η (P.restrict A)).bind K
  ext U hU
  have hKUm : Measurable (fun x => K x U) := (Measure.measurable_coe hU).comp hKm
  have hEval (S : Set Ω) : ((Measure.map η (P.restrict S)).bind K) U =
      ∫⁻ ω in S, K (η ω) U ∂P := by
    rw [Measure.bind_apply hU hKm.aemeasurable, lintegral_map hKUm hηm]
  have hPieceEval n : P.restrict (E n) (F ⁻¹' U) = ∫⁻ ω in E n, K (η ω) U ∂P := by
    rw [← hEval, ← hPiece n, Measure.map_apply hFm hU]
  rw [Measure.map_apply hFm hU, hEval, ← hUnion,
    Measure.restrict_iUnion_apply_eq_iSup hDirected (hFm hU),
    setLIntegral_iUnion_of_directed _ hDirected]
  exact congrArg (fun f : ℕ → ℝ≥0∞ => ⨆ n, f n) (funext hPieceEval)

/-- The law of the literal future at any finite stopping time is the
deterministic-start mixture from the actual state at the clock, on every
event in its stopped sigma algebra. -/
theorem globalScalarSolution_stoppedFuture_pathLaw_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (Z : ∀ x, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    (x : ℝ) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω t => (Z x).path (r ω+t) ω) (P.restrict A) =
      (Measure.map (fun ω => (Z x).path (r ω) ω) (P.restrict A)).bind
        (fun y => Measure.map (fun ω t => (Z y).path t ω) P) := by
  let ℱr := stoppedShiftFiltration ℱ r hr
  let Br := fun t ω => brownianFuture B r ω t
  let hBr := brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr
  let hBra := brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr
  have hindr : ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Br t ω-Br s ω) inferInstance) (ℱr s) P :=
    fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst
  have hnullr (N : Set Ω) (_ : MeasurableSet N) (hN : P N=0) : MeasurableSet[ℱr 0] N :=
    le_stoppedShiftFiltration hr 0 N (hNull N hN)
  let Y (y : ℝ) : GlobalScalarSolution P Br hBr ℱr hBra hindr σ hσ.continuous y :=
    (exists_global_scalar_bounded hBr ℱr hBra hindr hnullr σ L C hσ hσb y).some
  have hInd : Indep (MeasurableSpace.comap (fun ω t => Br t ω) inferInstance) (ℱr 0) P := by
    rw [show ℱr 0 = hr.measurableSpace from stoppedShiftFiltration_zero hr]
    exact brownianFuture_indep_of_stoppingTime hB hBa hind hr
  have hAr : MeasurableSet[ℱr 0] A := (stoppedShiftFiltration_zero hr).symm ▸ hA
  have hLaw := randomInitialScalarSolution_pathLaw_eq_bind_of_initial hσ hσb Y
    (globalScalarSolution_stoppedShiftedRandomInitial hNull (Z x) hr) hInd hAr
  have hZ (y : ℝ) : Measure.map (fun ω t => (Y y).path t ω) P =
      Measure.map (fun ω t => (Z y).path t ω) P :=
    (global_scalar_path_identDistrib hBr hB ℱr ℱ hBra hBa hindr hind σ L C hσ hσb y (Y y) (Z y)).map_eq
  simpa only [globalScalarSolution_stoppedShiftedRandomInitial, stoppedShiftIntegrand, hZ] using hLaw

end InterlacingDiffusions.Stochastic.ScalarStartLaw
