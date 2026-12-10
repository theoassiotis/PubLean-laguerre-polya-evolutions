module

public import GLNSpde.Finite.ClosedLogPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Common-noise weak continuity of the closed positive entry path laws.
No generator or boundary stochastic equation is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology Classical
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- A total measurable common-noise realization of the closed log entry
law, with the constant initial row used outside the probability-one set. -/
def closedLogSolutionMap (θ : ℝ) (a : ClosedLogRow n) (w : LogRowPath n) : LogRowPath n :=
  if hw : w ∈ closedLogNoiseSet θ a.val a.property then closedLogLimitPath θ a.val a.property ⟨w, hw⟩
  else ContinuousMap.const _ a.val

theorem closedLogSolutionMap_measurable (θ : ℝ) (a : ClosedLogRow n) :
    Measurable (closedLogSolutionMap θ a) :=
  (closedLogLimitPath_measurable θ a.val a.property).dite measurable_const
    (closedLogNoiseSet_measurable θ a.val a.property)

theorem closedLogSolutionMap_law (θ : ℝ) (a : ClosedLogRow n) :
    (logWienerPathMeasure n).map (closedLogSolutionMap θ a) =
      (closedLogPathProbability θ a.val a.property : Measure (LogRowPath n)) := by
  rw [← (closedLogNoiseMeasure_preserving θ a.val a.property).map_eq,
    Measure.map_map (closedLogSolutionMap_measurable θ a) measurable_subtype_coe]
  change (closedLogNoiseMeasure θ a.val a.property).map
    ((closedLogSolutionMap θ a) ∘ Subtype.val) =
      (closedLogNoiseMeasure θ a.val a.property).map (closedLogLimitPath θ a.val a.property)
  congr 1
  funext w
  simp only [Function.comp_def, closedLogSolutionMap, dite_eq_left w.property]

/-- Diagonal strict approximants have exactly the same added ordering
perturbation, so their common-noise contraction bound is the distance of
the unperturbed initial rows. It passes to the closed path limit. -/
theorem closedLogSolutionMap_dist_le (θ : ℝ) (a c : ClosedLogRow n) (w : LogRowPath n)
    (ha : w ∈ closedLogNoiseSet θ a.val a.property) (hc : w ∈ closedLogNoiseSet θ c.val c.property)
    (t : Time) :
    dist (closedLogSolutionMap θ a w t) (closedLogSolutionMap θ c w t) ≤
      Real.sqrt (∑ i, (a.val i-c.val i)^2) := by
  let wa : ClosedLogNoiseSpace θ a.val a.property := ⟨w, ha⟩
  let wc : ClosedLogNoiseSpace θ c.val c.property := ⟨w, hc⟩
  have hbound (k : ℕ) :
      dist (closedLogApproxPath θ a.val a.property k wa t) (closedLogApproxPath θ c.val c.property k wc t) ≤
        Real.sqrt (∑ i, (a.val i-c.val i)^2) := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have h := totalCanonicalLogReadout_coordinate_bound θ (strictLogRowApprox a.val a.property k)
      (strictLogRowApprox c.val c.property k) (mem_iInter.mp ha k) (mem_iInter.mp hc k) t i
    have he : (∑ j, ((strictLogRowApprox a.val a.property k).val j - (strictLogRowApprox c.val c.property k).val j)^2) =
        ∑ j, (a.val j-c.val j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [strictLogRowApprox]
      congr 1
      ring
    rw [he] at h
    exact h
  have hlim := ((closedLogLimitPath_uniform θ a.val a.property wa).tendsto_at t).dist
    ((closedLogLimitPath_uniform θ c.val c.property wc).tendsto_at t)
  have h := le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  simpa only [closedLogSolutionMap, dite_eq_left ha, dite_eq_left hc] using h

theorem closedLogSolutionMap_tendsto {θ : ℝ} {a : ℕ → ClosedLogRow n} {c : ClosedLogRow n}
    (ha : Tendsto a atTop (𝓝 c)) {w : LogRowPath n}
    (hw : ∀ k, w ∈ closedLogNoiseSet θ (a k).val (a k).property)
    (hc : w ∈ closedLogNoiseSet θ c.val c.property) :
    Tendsto (fun k => closedLogSolutionMap θ (a k) w) atTop (𝓝 (closedLogSolutionMap θ c w)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro S _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hd : Tendsto (fun k => Real.sqrt (∑ i, ((a k).val i-c.val i)^2)) atTop (𝓝 0) := by
    have hf : Continuous (fun b : ClosedLogRow n => Real.sqrt (∑ i, (b.val i-c.val i)^2)) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).pow _)
    simpa [Function.comp_def] using hf.continuousAt.tendsto.comp ha
  filter_upwards [hd.eventually_lt_const hε] with k hk t _
  simpa only [dist_comm] using (closedLogSolutionMap_dist_le θ (a k) c w (hw k) hc t).trans_lt hk

/-- Weak continuity on the entire closed increasing real log chamber,
including tied starting rows, for the full compact-open path law. -/
theorem continuous_closedLogPathProbability (θ : ℝ) (n : ℕ) :
    Continuous (fun a : ClosedLogRow n => closedLogPathProbability θ a.val a.property) := by
  rw [continuous_iff_seqContinuous]
  intro a c ha
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmean (b : ClosedLogRow n) :
      (∫ p, f p ∂(closedLogPathProbability θ b.val b.property : Measure (LogRowPath n))) =
        ∫ w, f (closedLogSolutionMap θ b w) ∂logWienerPathMeasure n := by
    rw [← closedLogSolutionMap_law θ b]
    exact integral_map (closedLogSolutionMap_measurable θ b).aemeasurable f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun k => ∫ p, f p ∂(closedLogPathProbability θ (a k).val (a k).property : Measure (LogRowPath n))) atTop
    (𝓝 (∫ p, f p ∂(closedLogPathProbability θ c.val c.property : Measure (LogRowPath n))))
  simp_rw [hmean]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (closedLogSolutionMap_measurable θ (a k))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · filter_upwards [ae_all_iff.mpr (fun k => closedLogNoiseSet_full θ (a k).val (a k).property),
      closedLogNoiseSet_full θ c.val c.property] with w hw hc
    exact f.continuous.continuousAt.tendsto.comp (closedLogSolutionMap_tendsto ha hw hc)

/-- Total positive physical path readout, on the same common Wiener space. -/
def closedPositiveSolutionMap (θ : ℝ) (a : ClosedLogRow n) (w : LogRowPath n) : Path (WPlus n) :=
  if hw : w ∈ closedLogNoiseSet θ a.val a.property then closedPositivePath θ a.val a.property ⟨w, hw⟩
  else ContinuousMap.const _ (closedExpReverseRow a)

theorem closedPositiveSolutionMap_measurable (θ : ℝ) (a : ClosedLogRow n) :
    Measurable (closedPositiveSolutionMap θ a) :=
  (closedPositivePath_measurable θ a.val a.property).dite measurable_const
    (closedLogNoiseSet_measurable θ a.val a.property)

theorem closedPositiveSolutionMap_law (θ : ℝ) (a : ClosedLogRow n) :
    (logWienerPathMeasure n).map (closedPositiveSolutionMap θ a) =
      (closedPositivePathProbability θ a.val a.property : Measure (Path (WPlus n))) := by
  rw [← (closedLogNoiseMeasure_preserving θ a.val a.property).map_eq,
    Measure.map_map (closedPositiveSolutionMap_measurable θ a) measurable_subtype_coe]
  change (closedLogNoiseMeasure θ a.val a.property).map
    ((closedPositiveSolutionMap θ a) ∘ Subtype.val) =
      (closedLogNoiseMeasure θ a.val a.property).map (closedPositivePath θ a.val a.property)
  congr 1
  funext w
  simp only [Function.comp_def, closedPositiveSolutionMap, dite_eq_left w.property]

theorem closedPositiveSolutionMap_tendsto {θ : ℝ} {a : ℕ → ClosedLogRow n} {c : ClosedLogRow n}
    (ha : Tendsto a atTop (𝓝 c)) {w : LogRowPath n}
    (hw : ∀ k, w ∈ closedLogNoiseSet θ (a k).val (a k).property)
    (hc : w ∈ closedLogNoiseSet θ c.val c.property) :
    Tendsto (fun k => closedPositiveSolutionMap θ (a k) w) atTop (𝓝 (closedPositiveSolutionMap θ c w)) := by
  let R : C((Fin n → ℝ), (Fin n → ℝ)) :=
    ⟨fun z i => Real.exp (z i.rev), continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i.rev)⟩
  let e : C(WPlus n, Fin n → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal
  have h := (ContinuousMap.continuous_postcomp R).tendsto _ |>.comp (closedLogSolutionMap_tendsto ha hw hc)
  have hid (b : ClosedLogRow n) : e.comp (closedPositiveSolutionMap θ b w) = R.comp (closedLogSolutionMap θ b w) := by
    by_cases hb : w ∈ closedLogNoiseSet θ b.val b.property
    · rw [closedPositiveSolutionMap, dite_eq_left hb, closedLogSolutionMap, dite_eq_left hb]
      rfl
    · rw [closedPositiveSolutionMap, dite_eq_right hb, closedLogSolutionMap, dite_eq_right hb]
      rfl
  apply (ContinuousMap.isEmbedding_postcomp e he).tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, hid] using h

/-- The physical positive entry path law is weakly continuous across ties
when parameterized by its weakly increasing real logarithmic row. -/
theorem continuous_closedPositivePathProbability (θ : ℝ) (n : ℕ) :
    Continuous (fun a : ClosedLogRow n => closedPositivePathProbability θ a.val a.property) := by
  rw [continuous_iff_seqContinuous]
  intro a c ha
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmean (b : ClosedLogRow n) :
      (∫ p, f p ∂(closedPositivePathProbability θ b.val b.property : Measure (Path (WPlus n)))) =
        ∫ w, f (closedPositiveSolutionMap θ b w) ∂logWienerPathMeasure n := by
    rw [← closedPositiveSolutionMap_law θ b]
    exact integral_map (closedPositiveSolutionMap_measurable θ b).aemeasurable f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun k => ∫ p, f p ∂(closedPositivePathProbability θ (a k).val (a k).property : Measure (Path (WPlus n)))) atTop
    (𝓝 (∫ p, f p ∂(closedPositivePathProbability θ c.val c.property : Measure (Path (WPlus n)))))
  simp_rw [hmean]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (closedPositiveSolutionMap_measurable θ (a k))).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · filter_upwards [ae_all_iff.mpr (fun k => closedLogNoiseSet_full θ (a k).val (a k).property),
      closedLogNoiseSet_full θ c.val c.property] with w hw hc
    exact f.continuous.continuousAt.tendsto.comp (closedPositiveSolutionMap_tendsto ha hw hc)

/-- The positive part of the finite decreasing closed physical chamber;
coordinates may coincide, and zero coordinates are excluded. -/
abbrev PositiveFiniteRow (n : ℕ) := {x : WPlus n // ∀ i, 0 < x.val i}

def positiveFiniteRowLog (x : PositiveFiniteRow n) : ClosedLogRow n :=
  ⟨fun i => Real.log (x.val.val i.rev), fun i _j hij =>
    Real.log_le_log (x.property i.rev) (x.val.property.1 (Fin.rev_le_rev.mpr hij))⟩

theorem positiveFiniteRowLog_continuous : Continuous (positiveFiniteRowLog (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  have hcoord : Continuous (fun q : PositiveFiniteRow n => q.val.val i.rev) :=
    (continuous_apply i.rev).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact ContinuousAt.comp' (f := fun q : PositiveFiniteRow n => q.val.val i.rev) (x := x)
    (Real.continuousAt_log (x.property i.rev).ne') hcoord.continuousAt

@[simp] theorem closedExpReverseRow_positiveFiniteRowLog (x : PositiveFiniteRow n) :
    closedExpReverseRow (positiveFiniteRowLog x) = x.val := by
  apply Subtype.ext
  funext i
  change Real.exp (Real.log (x.val.val i.rev.rev)) = x.val.val i
  rw [Fin.rev_rev, Real.exp_log (x.property i)]

/-- The actual positive finite path law indexed by physical decreasing
rows, including ties. It is a law in the closed nonnegative carrier. -/
def positiveFiniteEntryPathLaw (θ : ℝ) (x : PositiveFiniteRow n) : PathLaw (WPlus n) :=
  closedPositivePathProbability θ (positiveFiniteRowLog x).val (positiveFiniteRowLog x).property

theorem positiveFiniteEntryPathLaw_start (θ : ℝ) (x : PositiveFiniteRow n) :
    startsAt (positiveFiniteEntryPathLaw θ x) x.val := by
  have h := closedPositivePathProbability_start θ (positiveFiniteRowLog x).val (positiveFiniteRowLog x).property
  rwa [closedExpReverseRow_positiveFiniteRowLog] at h

/-- Weak compact-open continuity on the positive physical chamber,
including tied coordinates. -/
theorem continuous_positiveFiniteEntryPathLaw (θ : ℝ) (n : ℕ) :
    Continuous (positiveFiniteEntryPathLaw θ : PositiveFiniteRow n → PathLaw (WPlus n)) :=
  (continuous_closedPositivePathProbability θ n).comp positiveFiniteRowLog_continuous

/-- The closed positive path construction agrees with the existing strict
physical weak-SDE law wherever the initial logarithmic row is strict. -/
theorem closedPositivePathProbability_eq_strict (θ : ℝ) (x : StrictY n) :
    closedPositivePathProbability θ x.val x.property.monotone = strictCanonicalPhysicalLaw θ x := by
  let e := positiveLogChamberHomeomorph n
  have hx : Tendsto (fun k => strictLogRowApprox x.val x.property.monotone k) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (strictLogRowApprox_tendsto x.val x.property.monotone)
  have hy := e.continuous.continuousAt.tendsto.comp hx
  have h := (continuous_strictGLFiniteLaw θ n).continuousAt.tendsto.comp hy
  have h' : Tendsto (fun k => strictCanonicalPhysicalLaw θ (strictLogRowApprox x.val x.property.monotone k)) atTop
      (𝓝 (strictCanonicalPhysicalLaw θ x)) := by
    simpa only [e, Function.comp_def, strictGLFiniteLaw, Homeomorph.symm_apply_apply] using h
  exact tendsto_nhds_unique (strictLogRowApprox_positivePathLaw_tendsto θ x.val x.property.monotone) h'

/-- Agreement of the entry family with the source-facing strict finite law
on the common positive simple carrier. -/
theorem positiveFiniteEntryPathLaw_eq_strict (θ : ℝ) (x : StrictWPlus n) :
    positiveFiniteEntryPathLaw θ (⟨x.val, x.property.2⟩ : PositiveFiniteRow n) = strictGLFiniteLaw θ x := by
  let z := (positiveLogChamberHomeomorph n).symm x
  change closedPositivePathProbability θ z.val z.property.monotone = strictCanonicalPhysicalLaw θ z
  exact closedPositivePathProbability_eq_strict θ z

end GLNSpde
