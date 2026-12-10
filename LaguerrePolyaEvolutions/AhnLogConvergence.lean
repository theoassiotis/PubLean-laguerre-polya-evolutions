import LaguerrePolyaEvolutions.ImportedSPDEInputs
import GLNSpde.Entire.PositiveGLGibbsLogPaths

/-! The normalized matrix log paths in Definition 1.3 of Assiotis–Li,
arXiv:2611.08073v1. The all-time coordinate positivity of the identity-start
boundary law suffices to construct a single ensemble law. -/

noncomputable section

open Filter MeasureTheory Set
open GLNSpde GLNSpde.Draft
open scoped Topology Matrix

namespace LaguerrePolyaEvolutions

private theorem measurableSet_positivePaths {S I : Type}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [Countable I] (x : S → I → ℝ) (hx : ∀ i, Continuous (fun y => x y i)) :
    MeasurableSet {p : Path S | ∀ t i, 0 < x (p t) i} := by
  let U (i : I) : Set S := (fun y => x y i) ⁻¹' Ioi 0
  have he : {p : Path S | ∀ t i, 0 < x (p t) i} =
      ⋂ m : ℕ, ⋂ i : I, {p : Path S | MapsTo p (compactCovering Time m) (U i)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hp m i t _ => hp t i, fun hp t i => ?_⟩
    obtain ⟨m, hm⟩ := exists_mem_compactCovering t
    exact hp m i hm
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun i =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_compactCovering Time m)
      (isOpen_Ioi.preimage (hx i))).measurableSet

private theorem ae_identityFinitePath_positive (n : ℕ) :
    ∀ᵐ p ∂(closedGLFiniteLaw 0 (matrixIdentityRow n) : Measure (Path (WPlus n))),
      ∀ t i, 0 < (p t).val i := by
  let x : PositiveFiniteRow n := ⟨matrixIdentityRow n, fun _ => zero_lt_one⟩
  change ∀ᵐ p ∂(closedGLFiniteLaw 0 x.val : Measure (Path (WPlus n))), _
  rw [closedGLFiniteLaw_eq_positive 0 x]
  let a := positiveFiniteRowLog x
  change ∀ᵐ p ∂(closedLogNoiseMeasure 0 a.val a.property).map
    (closedPositivePath 0 a.val a.property), _
  exact (ae_map_iff (closedPositivePath_measurable _ _ _).aemeasurable
    (measurableSet_positivePaths (fun y : WPlus n => y.val)
      (fun i => (continuous_apply i).comp continuous_subtype_val))).mpr
    (ae_of_all _ fun p t i => closedPositivePath_positive _ _ _ p t i)

private def finiteLogCoordinates {n : ℕ} (p : FiniteLinePath n) : FiniteLinePath n := by
  classical
  exact if hp : ∀ t i, 0 < p t i then logCoordinates ⟨p, hp⟩ else 0

private theorem finiteLogCoordinates_apply_of_pos {n : ℕ} {p : FiniteLinePath n}
    (hp : ∀ t i, 0 < p t i) (t : Time) (i : Fin n) :
    finiteLogCoordinates p t i = Real.log (p t i) := by
  simp only [finiteLogCoordinates, dite_eq_left hp, logCoordinates_apply]

private theorem measurable_finiteLogCoordinates {n : ℕ} :
    Measurable (finiteLogCoordinates (n := n)) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun t => Measurable.of_eval fun i => ?_
  have he : (fun p => finiteLogCoordinates (n := n) p t i) =
      fun p => if ∀ t i, 0 < p t i then Real.log (p t i) else 0 := by
    funext p
    by_cases hp : ∀ t i, 0 < p t i
    · rw [ite_eq_left hp, finiteLogCoordinates_apply_of_pos hp]
    · simp only [finiteLogCoordinates, dite_eq_right hp, ite_eq_right hp, ContinuousMap.zero_apply,
        Pi.zero_apply]
  rw [he]
  exact Measurable.ite (measurableSet_positivePaths (S := Fin n → ℝ) (I := Fin n) id continuous_apply)
    (Real.measurable_log.comp ((measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)))
    measurable_const

private def normalizedFiniteLogPath {n : ℕ} (p : Path (WPlus n)) : FiniteLinePath n :=
  finiteLogCoordinates (rankNormalizePositivePath p)

private theorem measurable_normalizedFiniteLogPath {n : ℕ} :
    Measurable (normalizedFiniteLogPath (n := n)) :=
  measurable_finiteLogCoordinates.comp continuous_rankNormalizePositivePath.measurable

private theorem normalizedFiniteLogPath_apply {n : ℕ} {p : Path (WPlus n)}
    (hp : ∀ t i, 0 < (p t).val i) (t : Time) (i : Fin n) :
    normalizedFiniteLogPath p t i = Real.log ((p t).val i / (n : ℝ)) := by
  have hnorm (s : Time) (j : Fin n) : 0 < rankNormalizePositivePath p s j := by
    rw [rankNormalizePositivePath_apply]
    exact div_pos (hp s j) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt))
  rw [normalizedFiniteLogPath, finiteLogCoordinates_apply_of_pos hnorm,
    rankNormalizePositivePath_apply]

/-- The all-time finite-rank log path law obtained from the closed GL particle
law with unit initial coordinates. -/
def ahnIdentityFiniteLaw (n : ℕ) : PathLaw (Fin (n + 1) → ℝ) :=
  (closedGLFiniteLaw 0 (matrixIdentityRow (n + 1))).map normalizedFiniteLogPath

/-- The unit-start finite log law has a matrix sampler with the scaling in (9). -/
theorem ahnIdentityFiniteLaw_spec (n : ℕ) : IsAhnFiniteLaw n (ahnIdentityFiniteLaw n) := by
  obtain ⟨M, hstart, hsolve, hM⟩ := ahnIdentityFiniteMatrixLink_imported n
  let f := normalizedFiniteLogPath (n := n + 1) ∘ glMatrix_edgeSpectrumPath
  refine ⟨M, hstart, hsolve, f, measurable_normalizedFiniteLogPath.comp
    continuous_glMatrix_edgeSpectrumPath.measurable, ?_, ?_⟩
  · have hpos : ∀ᵐ Y ∂(M : Measure (Path (ComplexMatrix (n + 1)))),
        ∀ t i, 0 < (glMatrix_edgeSpectrumPath Y t).val i := by
      apply ae_of_ae_map (p := fun q : Path (WPlus (n + 1)) => ∀ t i, 0 < (q t).val i)
        continuous_glMatrix_edgeSpectrumPath.measurable.aemeasurable
      rw [← ProbabilityMeasure.toMeasure_map, ← hM]
      exact ae_identityFinitePath_positive (n + 1)
    filter_upwards [hpos] with Y hY
    intro t
    let x := glMatrix_sortedGram (Y (t / 4))
    have hx (i : Fin (n + 1)) : 0 < x.val i := by
      have hi := hY t i
      rw [glMatrix_edgeSpectrumPath_apply] at hi
      exact pos_of_mul_pos_right hi (Real.exp_nonneg _)
    refine ⟨x, glMatrix_sortedGram_spec _, hx, fun i => ?_⟩
    change normalizedFiniteLogPath (glMatrix_edgeSpectrumPath Y) t i = _
    rw [normalizedFiniteLogPath_apply hY]
    apply Real.exp_injective
    rw [Real.exp_log (div_pos (hY t i) (Nat.cast_pos.mpr (Nat.succ_pos n))),
      exp_ahnScale (n + 1) t (Nat.succ_pos n) (hx i), glMatrix_edgeSpectrumPath_apply]
    exact congrArg (fun r : ℝ => r / ((n + 1 : ℕ) : ℝ)) (mul_comm _ _)
  · change _ = ((closedGLFiniteLaw 0 (matrixIdentityRow (n + 1))) :
      Measure (Path (WPlus (n + 1)))).map normalizedFiniteLogPath
    rw [← Measure.map_map measurable_normalizedFiniteLogPath
      continuous_glMatrix_edgeSpectrumPath.measurable, ← ProbabilityMeasure.toMeasure_map, ← hM]

private def positiveTimeCoordinatePath (p : Path UpsilonPlus) : LinePath :=
  ⟨fun t i => (p t.val).val.1 i, continuous_pi fun i =>
    (glPositiveCoordinate i).continuous.comp (p.continuous.comp continuous_subtype_val)⟩

private theorem continuous_positiveTimeCoordinatePath : Continuous positiveTimeCoordinatePath := by
  let coordinates : C(UpsilonPlus, ℕ → ℝ) :=
    ⟨fun y => y.val.1, continuous_pi fun i => (glPositiveCoordinate i).continuous⟩
  let positiveTimes : C(PositiveTime, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  change Continuous (fun p : Path UpsilonPlus => coordinates.comp (p.comp positiveTimes))
  exact (ContinuousMap.continuous_postcomp coordinates).comp
    (ContinuousMap.continuous_precomp positiveTimes)

private def identityLogPath (p : Path UpsilonPlus) : LinePath :=
  logLineCoordinates (positiveTimeCoordinatePath p)

private theorem measurable_identityLogPath : Measurable identityLogPath :=
  measurable_logLineCoordinates.comp continuous_positiveTimeCoordinatePath.measurable

private theorem identityLogPath_apply {p : Path UpsilonPlus}
    (hp : ∀ t : Time, 0 < t → ∀ i : ℕ, 0 < (p t).val.1 i)
    (t : PositiveTime) (i : ℕ) :
    identityLogPath p t i = Real.log ((p t.1).val.1 i) := by
  exact logLineCoordinates_apply_of_pos (fun s j => hp s.val s.property j) t i

/-- The full log path law at positive times, obtained from the enhanced GL
boundary law at parameter zero and the identity-start boundary state. -/
def ahnIdentityLogLaw : ProbabilityMeasure LinePath :=
  (glBoundaryPathFamily 0 expNegCoordinates).map identityLogPath

private def bridgePathsToWindow {ε T : Time} {k : ℕ} (p : BridgePaths ε T k) :
    C(Icc ε T, Fin k → ℝ) :=
  ⟨fun t i => p i t, continuous_pi fun i => (p i).continuous⟩

private theorem continuous_bridgePathsToWindow {ε T : Time} {k : ℕ} :
    Continuous (bridgePathsToWindow (ε := ε) (T := T) (k := k)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

private theorem probabilityMap_comp {U V W : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (μ : ProbabilityMeasure U) {f : U → V} {g : V → W}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg hf

private theorem identityFiniteLogWindow_eq (ε T : Time) {k n : ℕ} (hkn : k ≤ n + 1) :
    (ahnIdentityFiniteLaw n).map (restrictFinite ε T hkn) =
      ((glFiniteEnhancedLaw (closedGLFiniteLaw 0 (matrixIdentityRow (n + 1)))).map
        (positiveLogWindow 0 k ε T)).map bridgePathsToWindow := by
  unfold ahnIdentityFiniteLaw glFiniteEnhancedLaw
  rw [probabilityMap_comp _ measurable_normalizedFiniteLogPath
      (continuous_restrictFinite ε T hkn).measurable,
    probabilityMap_comp _ (measurable_positiveLogWindow 0 k ε T)
      continuous_bridgePathsToWindow.measurable,
    probabilityMap_comp _ continuous_glFiniteEnhancedPath.measurable
      (continuous_bridgePathsToWindow.measurable.comp (measurable_positiveLogWindow 0 k ε T))]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [ae_identityFinitePath_positive (n + 1)] with p hp
  have hcoord (t : Time) (i : Fin k) :
      ((glFiniteEnhancedPath p) t).val.1 (0 + i.val) =
        (p t).val (Fin.castLE hkn i) / ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.zero_add]
    exact glFiniteEnhancedRow_coordinate (p t) (Fin.castLE hkn i)
  have hdomain : glFiniteEnhancedPath p ∈ positiveLogWindowDomain 0 k ε T := by
    intro i t
    rw [hcoord]
    exact div_pos (hp t.val (Fin.castLE hkn i)) (Nat.cast_pos.mpr (Nat.succ_pos n))
  ext t i
  change normalizedFiniteLogPath p t.val (Fin.castLE hkn i) =
    positiveLogWindow 0 k ε T (glFiniteEnhancedPath p) i t
  rw [normalizedFiniteLogPath_apply hp, positiveLogWindow_apply hdomain]
  change _ = Real.log (((glFiniteEnhancedPath p) t.val).val.1 (0 + i.val))
  rw [hcoord]

private theorem identityLogWindow_eq {ε T : Time} (hε : 0 < ε) (k : ℕ)
    (hpos : ∀ᵐ p ∂(glBoundaryPathFamily 0 expNegCoordinates : Measure (Path UpsilonPlus)),
      ∀ t : Time, 0 < t → ∀ i : ℕ, 0 < (p t).val.1 i) :
    ahnIdentityLogLaw.map (restrictInfinite (k := k) (T := T) hε) =
      ((glBoundaryPathFamily 0 expNegCoordinates).map (positiveLogWindow 0 k ε T)).map
        bridgePathsToWindow := by
  unfold ahnIdentityLogLaw
  rw [probabilityMap_comp _ measurable_identityLogPath
      (continuous_restrictInfinite (T := T) hε k).measurable,
    probabilityMap_comp _ (measurable_positiveLogWindow 0 k ε T)
      continuous_bridgePathsToWindow.measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [hpos] with p hp
  have hdomain : p ∈ positiveLogWindowDomain 0 k ε T :=
    fun i t => hp t.val (hε.trans_le t.property.1) (0 + i.val)
  ext t i
  change identityLogPath p ⟨t.val, hε.trans_le t.property.1⟩ i.val =
    positiveLogWindow 0 k ε T p i t
  rw [identityLogPath_apply hp, positiveLogWindow_apply hdomain]
  change _ = Real.log ((p t.val).val.1 (0 + i.val))
  rw [Nat.zero_add]

private theorem tendsto_identityFiniteEnhancedLaw :
    Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw 0 (matrixIdentityRow (n + 1))))
      atTop (𝓝 (glBoundaryPathFamily 0 expNegCoordinates)) := by
  obtain ⟨μ, hgraph, hlim⟩ := (glBoundaryPathFamily_spec 0).2 expNegCoordinates
    (fun n => matrixIdentityRow (n + 1)) tendsto_matrixIdentityRow_enhanced
  exact hlim.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)

/-- Simultaneous positivity at all positive times for the identity-start
boundary law gives Definition 1.3 for a single law on continuous line paths. -/
theorem ahnIdentityLogLaw_spec
    (hpos : ∀ᵐ p ∂(glBoundaryPathFamily 0 expNegCoordinates : Measure (Path UpsilonPlus)),
      ∀ t : Time, 0 < t → ∀ i : ℕ, 0 < (p t).val.1 i) :
    IsAhnEnsembleLaw ahnIdentityLogLaw := by
  refine ⟨ahnIdentityFiniteLaw, ahnIdentityFiniteLaw_spec, ?_⟩
  intro k ε T hε _
  have hdomain : ∀ᵐ p ∂(glBoundaryPathFamily 0 expNegCoordinates : Measure (Path UpsilonPlus)),
      p ∈ positiveLogWindowDomain 0 (k + 1) ε T :=
    hpos.mono fun _ hp i t => hp t.val (hε.trans_le t.property.1) (0 + i.val)
  have hlog := tendsto_positiveLogWindowLaw tendsto_identityFiniteEnhancedLaw 0 (k + 1) ε T hdomain
  have hwindow := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlog
    continuous_bridgePathsToWindow
  have hshift : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    by simpa only [Nat.add_comm k] using tendsto_add_atTop_nat k
  rw [identityLogWindow_eq hε (k + 1) hpos]
  apply (hwindow.comp hshift).congr
  intro n
  exact (identityFiniteLogWindow_eq ε T (n := k + n) (k := k + 1) (by omega)).symm

/-- The exact identity-start boundary positivity statement suffices for
existence in Definition 1.3. -/
theorem ahnEnsembleExists_of_identityStart_positivity
    (hpos : ∀ᵐ p ∂(glBoundaryPathFamily 0 expNegCoordinates : Measure (Path UpsilonPlus)),
      ∀ t : Time, 0 < t → ∀ i : ℕ, 0 < (p t).val.1 i) :
    ahnEnsembleExists :=
  ⟨ahnIdentityLogLaw, ahnIdentityLogLaw_spec hpos⟩

end LaguerrePolyaEvolutions
