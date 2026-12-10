module

public import GLNSpde.Finite.ClosedMarkovKernel

/-! Chapman–Kolmogorov and zero-time identities for the actual tied positive
finite process, and joint continuity of its bounded continuous actions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical BoundedContinuousFunction
namespace GLNSpde
open Draft
variable {n : ℕ}

@[simp] theorem closedLogStateSolution_initial (θ : ℝ) (a : ClosedLogRow n) (w : LogRowPath n) :
    closedLogStateSolution θ a w 0 = a := by
  apply Subtype.ext
  by_cases hw : w ∈ closedLogNoiseSet θ a.val a.property
  · change closedLogSolutionMap θ a w 0 = a.val
    rw [closedLogSolutionMap, dite_eq_left hw, closedLogLimitPath_initial]
  · change closedLogSolutionMap θ a w 0 = a.val
    rw [closedLogSolutionMap, dite_eq_right hw]
    rfl

@[simp] theorem closedLogTransitionKernel_zero (θ : ℝ) :
    closedLogTransitionKernel (n := n) θ 0 = Kernel.id := by
  ext1 a
  change ((logWienerPathMeasure n).map (closedLogStateSolution θ a)).map (fun p => p 0) = Kernel.id a
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) (closedLogStateSolution_measurable θ a)]
  have he : (fun p : Path (ClosedLogRow n) => p 0) ∘ closedLogStateSolution θ a = fun _ => a :=
    funext (closedLogStateSolution_initial θ a)
  rw [he, Measure.map_const, measure_univ, one_smul, Kernel.id_apply]

/-- Exact Chapman–Kolmogorov on every closed logarithmic initial row. -/
theorem closedLogTransitionKernel_comp (θ : ℝ) (s u : Time) :
    closedLogTransitionKernel (n := n) θ u ∘ₖ closedLogTransitionKernel θ s = closedLogTransitionKernel θ (s+u) := by
  ext a B hB
  have h := closedLogStatePathLaw_terminal_event θ a s u (A := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  have he := congrArg (fun μ : Measure (ClosedLogRow n) => μ B) h
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)] at he
  rw [Kernel.comp_apply' _ _ _ hB]
  change (∫⁻ z, closedLogTransitionKernel θ u z B
    ∂(closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))).map (fun p => p s)) = _
  rw [lintegral_map ((closedLogTransitionKernel θ u).measurable_coe hB) (ContinuousMap.measurable_eval s)]
  exact he.symm

@[simp] theorem positiveFiniteTransitionKernel_zero (θ : ℝ) :
    positiveFiniteTransitionKernel (n := n) θ 0 = Kernel.id := by
  let e := closedPositiveLogHomeomorph n
  ext1 x
  rw [positiveFiniteTransitionKernel, closedLogTransitionKernel_zero, transportKernel,
    Kernel.map_apply _ e.continuous.measurable, Kernel.comap_apply, Kernel.id_apply,
    Measure.map_dirac' e.continuous.measurable, Homeomorph.apply_symm_apply, Kernel.id_apply]

/-- Exact Chapman–Kolmogorov on the physical positive carrier, with ties. -/
theorem positiveFiniteTransitionKernel_comp (θ : ℝ) (s u : Time) :
    positiveFiniteTransitionKernel (n := n) θ u ∘ₖ positiveFiniteTransitionKernel θ s =
      positiveFiniteTransitionKernel θ (s+u) := by
  let e := (closedPositiveLogHomeomorph n).toMeasurableEquiv
  change mapKernelEquiv e e (closedLogTransitionKernel θ u) ∘ₖ
    mapKernelEquiv e e (closedLogTransitionKernel θ s) = mapKernelEquiv e e (closedLogTransitionKernel θ (s+u))
  rw [mapKernelEquiv_comp, closedLogTransitionKernel_comp]

/-- Joint time-and-start continuity of the actual closed-log transition
expectation of every bounded continuous terminal function, including t=0. -/
theorem continuous_closedLogAction_joint (θ : ℝ) (f : ClosedLogRow n →ᵇ ℝ) :
    Continuous (fun q : Time × ClosedLogRow n => closedLogAction θ q.1 f q.2) := by
  rw [continuous_iff_seqContinuous]
  intro q c hq
  have ht := continuous_fst.continuousAt.tendsto.comp hq
  have ha := continuous_snd.continuousAt.tendsto.comp hq
  have hmean (v : Time × ClosedLogRow n) : closedLogAction θ v.1 f v.2 =
      ∫ w, f (closedLogStateSolution θ v.2 w v.1) ∂logWienerPathMeasure n :=
    integral_map (closedLogStateSolution_measurable θ v.2).aemeasurable
      (f.continuous.measurable.comp (ContinuousMap.measurable_eval v.1)).aestronglyMeasurable
  change Tendsto (fun k => closedLogAction θ (q k).1 f (q k).2) atTop (𝓝 (closedLogAction θ c.1 f c.2))
  simp_rw [hmean]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp ((ContinuousMap.measurable_eval (q k).1).comp
      (closedLogStateSolution_measurable θ (q k).2))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · filter_upwards [ae_all_iff.mpr (fun k => closedLogNoiseSet_full θ (q k).2.val (q k).2.property),
      closedLogNoiseSet_full θ c.2.val c.2.property] with w hw hc
    have hp := closedLogStateSolution_tendsto ha hw hc
    have hpair : Tendsto (fun k => (closedLogStateSolution θ (q k).2 w, (q k).1)) atTop
        (𝓝 (closedLogStateSolution θ c.2 w, c.1)) := by
      simpa only [Function.comp_def] using hp.prodMk_nhds ht
    have hev : Tendsto (fun k => closedLogStateSolution θ (q k).2 w (q k).1) atTop
        (𝓝 (closedLogStateSolution θ c.2 w c.1)) := by
      simpa only [Function.comp_def] using
        ((continuous_eval : Continuous (fun z : Path (ClosedLogRow n) × Time => z.1 z.2)).tendsto
          (closedLogStateSolution θ c.2 w, c.1)).comp hpair
    exact f.continuous.continuousAt.tendsto.comp hev

/-- The positive physical transition action is jointly continuous in time
and initial row, across ties and at time zero. -/
theorem continuous_positiveFiniteAction_joint (θ : ℝ) (f : PositiveFiniteRow n →ᵇ ℝ) :
    Continuous (fun q : Time × PositiveFiniteRow n => positiveFiniteAction θ q.1 f q.2) := by
  let e := closedPositiveLogHomeomorph n
  let f' := f.compContinuous (⟨e, e.continuous⟩ : C(ClosedLogRow n, PositiveFiniteRow n))
  have he (q : Time × PositiveFiniteRow n) : positiveFiniteAction θ q.1 f q.2 =
      closedLogAction θ q.1 f' (e.symm q.2) := by
    have h := positiveFiniteAction_log θ q.1 f (e.symm q.2)
    simpa only [e, f', Homeomorph.apply_symm_apply] using h
  exact (continuous_closedLogAction_joint θ f').comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)) |>.congr (fun q => (he q).symm)

end GLNSpde
