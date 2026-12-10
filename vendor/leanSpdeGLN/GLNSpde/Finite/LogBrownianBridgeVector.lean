module

public import GLNSpde.Finite.LogBrownianBridge
public import MatrixBougerol.FiniteBrownianFiltration

/-! Deterministic finite-family Brownian bridge decomposition for Gibbs
resampling. The entire bridge family is independent of the endpoint row. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft MatrixBougerol.FiniteBrownianFiltration

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → Ω → Path ℝ}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
private theorem raw_paths_independent (hpaths : iIndepFun B P) :
    iIndepFun (fun i ω t => B i ω t) P :=
  hpaths.comp (fun _ p t => p t)
    (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity of every bridge coordinate and every endpoint. -/
theorem brownianBridgeVector_endpoint_isGaussianProcess
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P) (hpaths : iIndepFun B P) (T : Time) :
    IsGaussianProcess (Sum.elim
      (fun p : ι × Time => brownianBridgeResidual T (B p.1) p.2)
      (fun i : ι => fun ω => B i ω T)) P := by
  have hG := driver_isGaussianProcess (fun i => (hB i).toIsPreBrownianReal)
    (raw_paths_independent hpaths)
  apply hG.of_isGaussianProcess
  rintro (⟨i, u⟩ | i)
  · refine ⟨{(i, min u T), (i, T)},
      (ContinuousLinearMap.proj (R := ℝ)
        (⟨(i, min u T), by simp⟩ : ({(i, min u T), (i, T)} : Finset (ι × Time)))) -
      (((min u T : Time) : ℝ) / (T : ℝ)) •
        (ContinuousLinearMap.proj (R := ℝ)
          (⟨(i, T), by simp⟩ : ({(i, min u T), (i, T)} : Finset (ι × Time)))), ?_⟩
    intro ω
    rfl
  · refine ⟨{(i, T)}, ContinuousLinearMap.proj (R := ℝ)
      (⟨(i, T), by simp⟩ : ({(i, T)} : Finset (ι × Time))), ?_⟩
    intro ω
    rfl

/-- The entire raw centered bridge family is independent of the entire
terminal row, including independence across different coordinates. -/
theorem brownianBridgeVector_raw_indep_endpoint
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P) (hpaths : iIndepFun B P)
    {T : Time} (hT : T ≠ 0) :
    IndepFun (fun ω (p : ι × Time) => brownianBridgeResidual T (B p.1) p.2 ω)
      (fun ω i => B i ω T) P := by
  have hG := brownianBridgeVector_endpoint_isGaussianProcess hB hpaths T
  apply hG.indepFun_of_covariance_eq_zero
    (fun p => hG.aemeasurable (Sum.inl p)) (fun i => hG.aemeasurable (Sum.inr i))
  rintro ⟨i, u⟩ j
  by_cases hij : i = j
  · subst j
    exact brownianBridgeResidual_endpoint_covariance (hB i) hT u
  have hp (i : ι) (t : Time) : MemLp (fun ω => B i ω t) 2 P :=
    ((hB i).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hcov (s t : Time) : cov[(fun ω => B i ω s), (fun ω => B j ω t); P] = 0 := by
    have hc := driver_covariance (fun i => (hB i).toIsPreBrownianReal)
      (raw_paths_independent hpaths) (i, s) (j, t)
    simpa [driver, hij] using hc
  change cov[(fun ω => B i ω (min u T) - ((min u T : Time) : ℝ) / (T : ℝ) * B i ω T),
    (fun ω => B j ω T); P] = 0
  rw [covariance_fun_sub_left (hp i (min u T)) ((hp i T).const_mul _) (hp j T),
    covariance_const_mul_left, hcov, hcov, mul_zero, sub_self]

/-- The complete family of compact-open centered bridge paths is independent
of the whole terminal row. -/
theorem brownianBridgeVectorPath_indep_endpoint
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P) (hpaths : iIndepFun B P)
    {T : Time} (hT : T ≠ 0) :
    IndepFun (fun ω i => brownianBridgeResidualPath T (B i) ω) (fun ω i => B i ω T) P := by
  apply indep_of_indep_of_le_left (brownianBridgeVector_raw_indep_endpoint hB hpaths hT)
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro i
  rw [MeasurableSpace.comap_comp, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : (ι × Time) → ℝ => p (i, u)) (measurable_pi_apply (i, u)) rfl

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
/-- The individual centered bridge paths retain coordinate independence. -/
theorem brownianBridgeVectorPath_independent (hpaths : iIndepFun B P) (T : Time) :
    iIndepFun (fun i ω => brownianBridgeResidualPath T (B i) ω) P := by
  have hmeas : Measurable (brownianBridgeResidualPath T (id : Path ℝ → Path ℝ)) :=
    measurable_brownianBridgeResidualPath T measurable_id
  exact hpaths.comp (fun _ => brownianBridgeResidualPath T (id : Path ℝ → Path ℝ)) (fun _ => hmeas)

omit [DecidableEq ι] [IsProbabilityMeasure P] in
/-- The exact terminal row law is the product of centered Gaussians of
variance T. -/
theorem brownianVector_endpoint_map
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P) (hpaths : iIndepFun B P)
    (hBm : ∀ i, Measurable (B i)) (T : Time) :
    P.map (fun ω i => B i ω T) = Measure.pi (fun _ : ι => gaussianReal 0 T) := by
  have hpoint : iIndepFun (fun i ω => B i ω T) P :=
    hpaths.comp (fun _ p => p T) (fun _ => ContinuousMap.measurable_eval T)
  have hm (i : ι) : Measurable (fun ω => B i ω T) :=
    (ContinuousMap.measurable_eval T).comp (hBm i)
  rw [hpoint.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  exact ((hB i).toIsPreBrownianReal.hasLaw_eval T).map_eq

/-- Full bridge and endpoint row factorization. The bridge family is itself
a product, and the terminal row is an independent product Gaussian. -/
theorem brownianBridgeVectorPath_endpoint_map
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P) (hpaths : iIndepFun B P)
    (hBm : ∀ i, Measurable (B i)) {T : Time} (hT : T ≠ 0) :
    P.map (fun ω => ((fun i => brownianBridgeResidualPath T (B i) ω), (fun i => B i ω T))) =
      (Measure.pi (fun i => P.map (brownianBridgeResidualPath T (B i)))).prod
        (Measure.pi (fun _ : ι => gaussianReal 0 T)) := by
  have hbridge : Measurable (fun ω i => brownianBridgeResidualPath T (B i) ω) :=
    Measurable.of_eval fun i => measurable_brownianBridgeResidualPath T (hBm i)
  have hend : Measurable (fun ω i => B i ω T) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval T).comp (hBm i)
  rw [(brownianBridgeVectorPath_indep_endpoint hB hpaths hT).map_prod_eq_prod_map_map
    hbridge.aemeasurable hend.aemeasurable,
    brownianVector_endpoint_map hB hpaths hBm T,
    (brownianBridgeVectorPath_independent hpaths T).map_fun_eq_pi_map
      (fun i => (measurable_brownianBridgeResidualPath T (hBm i)).aemeasurable)]

end GLNSpde
