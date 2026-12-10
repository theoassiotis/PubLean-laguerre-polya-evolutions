module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartExtended
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartFiltration
public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers

/-! Full joint restart of a finite family of independent Brownian drivers,
including the actual constructed completed and null-augmented basis. -/

@[expose] public section
noncomputable section

open Set MeasureTheory MeasurableSpace ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Deterministic recentering preserves the full joint future law of a
finite family with independent Brownian coordinate paths. -/
theorem brownianVectorFuture_identDistrib_const
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hBm : ∀ i t, Measurable (B i t))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0) :
    IdentDistrib (brownianFuture (fun t ω i => B i t ω) (fun _ => s))
      (fun ω t i => B i t ω) P P := by
  let shift (b : ℝ≥0 → ℝ) (t : ℝ≥0) := b (s + t) - b s
  have hShift : Measurable shift := Measurable.of_eval fun t =>
    (measurable_pi_apply (s + t)).sub (measurable_pi_apply s)
  let X (i : ι) (ω : Ω) := brownianFuture (B i) (fun _ => s) ω
  let Y (i : ι) (ω : Ω) (t : ℝ≥0) := B i t ω
  have hCoord (i : ι) : IdentDistrib (X i) (Y i) P P :=
    brownianFuture_identDistrib_const (hB i) (hBm i) s
  have hIndependent : iIndepFun X P := hPaths.comp (fun _ => shift) (fun _ => hShift)
  have hJoint : IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P P := by
    refine ⟨.of_eval fun i => (hCoord i).aemeasurable_fst,
      .of_eval fun i => (hCoord i).aemeasurable_snd, ?_⟩
    rw [hIndependent.map_fun_eq_pi_map (fun i => (hCoord i).aemeasurable_fst),
      hPaths.map_fun_eq_pi_map (fun i => (hCoord i).aemeasurable_snd)]
    exact congrArg Measure.pi (funext fun i => (hCoord i).map_eq)
  have hTranspose : Measurable (fun z : ι → ℝ≥0 → ℝ => fun t i => z i t) :=
    Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (measurable_pi_apply t).comp (measurable_pi_apply i)
  exact hJoint.comp hTranspose

/-- Actual copied Brownian whole paths retain full mutual independence on
the completed product. -/
theorem constructedBrownianDrivers_iIndepFun_paths (ι : Type*) [Fintype ι] :
    iIndepFun (fun i (ω : ConstructedBrownianDriverSpace ι) t =>
      constructedBrownianDriver ι i t ω) (constructedBrownianDriverMeasure ι) := by
  let P := gaussianSequenceMeasure
  let D : ℝ≥0 → NullMeasurableSpace _ P → ℝ := fun t ω => constructedBrownian t ω
  let : IsProbabilityMeasure P := gaussianSequenceMeasure_probability
  let : IsProbabilityMeasure P.completion := completion_probability P
  have hDm : ∀ t, Measurable (D t) :=
    scalarBrownian_completion_measurable P constructedBrownian constructedBrownian_isBrownianReal
  have hBase := finiteBrownianCopy_iIndepFun_paths (ι := ι) P.completion D hDm
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hBase ⊢
  intro S A hA
  exact hBase S hA

/-- On the actual constructed common filtration the complete vector of
increments is independent of the supplied past. -/
theorem constructedBrownianDrivers_vector_increment_indep (ι : Type*) [Fintype ι]
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i =>
      constructedBrownianDriver ι i t ω - constructedBrownianDriver ι i s ω) inferInstance)
      (constructedBrownianDriverFiltration ι s) (constructedBrownianDriverMeasure ι) := by
  let P := gaussianSequenceMeasure
  let D : ℝ≥0 → NullMeasurableSpace _ P → ℝ := fun t ω => constructedBrownian t ω
  let R := Measure.pi (fun _ : ι => P.completion)
  let Q := constructedBrownianDriverMeasure ι
  let : IsProbabilityMeasure P := gaussianSequenceMeasure_probability
  let : IsProbabilityMeasure P.completion := completion_probability P
  have hDm : ∀ t, Measurable (D t) :=
    scalarBrownian_completion_measurable P constructedBrownian constructedBrownian_isBrownianReal
  have hD : IsBrownianReal D P.completion :=
    scalarBrownian_isBrownianReal_completion P constructedBrownian constructedBrownian_isBrownianReal
  have hBase := finiteBrownianVector_increment_indep_past (ι := ι) P.completion D hD hDm s t hst
  exact indep_nullAugmentation_of_absolutelyContinuous (P := Q) (Q := Q)
    Measure.AbsolutelyContinuous.rfl _ _ (indep_completion R _ _ hBase)

private theorem brownianVector_deterministicFuture
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P) :
    let V := fun t ω i => B i t ω
    (∀ t, Measurable (V t)) ∧ (∀ᵐ ω ∂P, Continuous (V · ω)) ∧
      (∀ s, IdentDistrib (brownianFuture V (fun _ => s)) (fun ω t => V t ω) P P) ∧
      (∀ s, Indep (MeasurableSpace.comap (brownianFuture V (fun _ => s)) inferInstance)
        (ℱ s) P) := by
  have hAadapt : Adapted ℱ (fun t ω i => B i t ω) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval fun i => (hBa i t).measurable
  have hM (i t) : Measurable (B i t) := ((hBa i t).mono (ℱ.le t)).measurable
  have hC : ∀ᵐ ω ∂P, Continuous (fun t i => B i t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hB i).cont)] with ω hω
    exact continuous_pi hω
  exact ⟨fun t => Measurable.of_eval fun i => hM i t, hC,
    brownianVectorFuture_identDistrib_const hB hM hPaths,
    brownianFuture_indep_const_of_adapted hAadapt hind⟩

/-- Full joint Brownian future factorization after a finite actual stopping
time on a common filtration. Coordinate independence and independence of the
joint current increment from the past are the two independence inputs. -/
theorem brownianVectorFuture_map_restrict_of_stoppingTime
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    (P.restrict A).map (brownianFuture (fun t ω i => B i t ω) r) =
      P A • P.map (fun ω t i => B i t ω) := by
  obtain ⟨hM, hC, hLaw, hInd⟩ := brownianVector_deterministicFuture hB hBa hPaths hind
  exact brownianFuture_map_restrict_of_stoppingTime_of_deterministic
    hM hC hLaw hInd hr hA

/-- The literal entire Brownian vector after a finite clock is jointly
independent of the original stopped sigma algebra. -/
theorem brownianVectorFuture_indep_of_stoppingTime
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Indep (MeasurableSpace.comap (brownianFuture (fun t ω i => B i t ω) r) inferInstance)
      hr.measurableSpace P := by
  obtain ⟨hM, hC, hLaw, hInd⟩ := brownianVector_deterministicFuture hB hBa hPaths hind
  exact brownianFuture_indep_of_stoppingTime_of_deterministic
    hM hC hLaw hInd hr

/-- Joint future factorization on the finite-occurrence part of any stopped
event at an extended clock. -/
theorem brownianVectorFuture_map_restrict_of_stoppingTime_inter_finite
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict (A ∩ {ω | τ ω ≠ ⊤})).map
      (brownianFuture (fun t ω i => B i t ω) (fun ω => (τ ω).untopA)) =
      P (A ∩ {ω | τ ω ≠ ⊤}) • P.map (fun ω t i => B i t ω) := by
  obtain ⟨hM, hC, hLaw, hInd⟩ := brownianVector_deterministicFuture hB hBa hPaths hind
  have hFinite : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    ((measurableSet_singleton ⊤).preimage hτ.measurable).compl
  exact brownianFuture_map_restrict_of_stoppingTime_of_finite_event_of_deterministic
    hM hC hLaw hInd hτ (hA.inter hFinite) inter_subset_right

/-- The complete recentered vector has the same joint path law after an
actual finite stopping clock. -/
theorem brownianVectorFuture_identDistrib_of_stoppingTime
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    IdentDistrib (brownianFuture (fun t ω i => B i t ω) r) (fun ω t i => B i t ω) P P := by
  obtain ⟨hM, hC, hLaw, hInd⟩ := brownianVector_deterministicFuture hB hBa hPaths hind
  refine ⟨brownianFuture_aemeasurable_of_stoppingTime hM hC hr,
    (Measurable.of_eval hM).aemeasurable, ?_⟩
  simpa using brownianFuture_map_restrict_of_stoppingTime_of_deterministic hM hC hLaw hInd hr
    (A := univ) MeasurableSet.univ

/-- The literal restarted scalar drivers retain mutual independence of
their complete coordinate paths. -/
theorem brownianVectorFuture_iIndepFun_paths
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    iIndepFun (fun i ω => brownianFuture (B i) r ω) P := by
  let X (i : ι) (ω : Ω) := brownianFuture (B i) r ω
  let Y (i : ι) (ω : Ω) (t : ℝ≥0) := B i t ω
  have hTrans : Measurable (fun b : ℝ≥0 → ι → ℝ => fun i t => b t i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (measurable_pi_apply t)
  have hJoint : IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P P :=
    (brownianVectorFuture_identDistrib_of_stoppingTime hB hBa hPaths hind hr).comp hTrans
  have hCoord (i : ι) : IdentDistrib (X i) (Y i) P P := hJoint.comp (measurable_pi_apply i)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hCoord i).aemeasurable_fst)).mpr
  calc
    _ = P.map (fun ω i => Y i ω) := hJoint.map_eq
    _ = Measure.pi (fun i => P.map (Y i)) :=
      hPaths.map_fun_eq_pi_map (fun i => (hCoord i).aemeasurable_snd)
    _ = Measure.pi (fun i => P.map (X i)) :=
      congrArg Measure.pi (funext fun i => (hCoord i).map_eq.symm)

/-- After an actual finite stopping clock, all recentered drivers are
Brownian on the common shifted filtration. Their whole coordinate paths
remain mutually independent and the full next vector increment is
independent of the shifted past. -/
theorem brownianVectorFuture_contract_of_stoppingTime
    {ι Ω : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    let C := fun i t ω => brownianFuture (B i) r ω t
    let ℱr := stoppedShiftFiltration ℱ r hr
    (∀ i, IsBrownianReal (C i) P) ∧ (∀ i, StronglyAdapted ℱr (C i)) ∧
      iIndepFun (fun i ω t => C i t ω) P ∧
      (∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω i => C i t ω - C i s ω) inferInstance) (ℱr s) P) ∧
      (∀ N : Set Ω, P N = 0 → MeasurableSet[ℱr 0] N) := by
  have hIncr (i s t) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P :=
    indep_of_indep_of_le_left (hind s t hst)
      (MeasurableSpace.comap_le_comap_of_eq_comp (fun z : ι → ℝ => z i) (measurable_pi_apply i) rfl)
  obtain ⟨hM, hC, hLaw, hInd⟩ := brownianVector_deterministicFuture hB hBa hPaths hind
  refine ⟨fun i => brownianFuture_isBrownianReal_of_stoppingTime (hB i) (hBa i) (hIncr i) hr,
    fun i => brownianFuture_stronglyAdapted_stoppedShiftFiltration (hBa i) (hB i).cont hNull hr,
    brownianVectorFuture_iIndepFun_paths hB hBa hPaths hind hr, ?_,
    fun N hN => le_stoppedShiftFiltration hr 0 N (hNull N hN)⟩
  intro s t hst
  exact brownianFuture_increment_indep_stoppedShiftFiltration_of_deterministic hM hC hLaw hInd
    hr hst

end InterlacingDiffusions.Stochastic
