module

public import GLNSpde.Finite.StrictGLContinuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous path laws entering from the closed logarithmic chamber.
The construction is a common-Wiener uniform limit of strict starts. It
asserts no boundary SDE or Feller-generator statement. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- A concrete strict approximation of a weakly increasing real row. -/
def strictLogRowApprox (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) : StrictY n :=
  ⟨fun i => a i + (i.val : ℝ) / ((k : ℝ)+1), by
    intro i j hij
    exact add_lt_add_of_le_of_lt (ha hij.le)
      ((div_lt_div_iff_of_pos_right (by positivity : 0 < (k : ℝ)+1)).mpr (by exact_mod_cast hij))⟩

theorem strictLogRowApprox_tendsto (a : Fin n → ℝ) (ha : Monotone a) :
    Tendsto (fun k => (strictLogRowApprox a ha k).val) atTop (𝓝 a) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hi : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    by
      have h := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  simpa only [strictLogRowApprox, div_eq_mul_inv, mul_zero, add_zero] using
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hi) :
      Tendsto (fun k : ℕ => a i + (i.val : ℝ) * ((k : ℝ)+1)⁻¹) atTop (𝓝 (a i + (i.val : ℝ)*0)))

/-- A probability-one measurable set of noises simultaneously realizable
from every strict approximating row. -/
def closedLogNoiseSet (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) : Set (LogRowPath n) :=
  ⋂ k : ℕ, Set.range (canonicalLogNoiseFrom θ (strictLogRowApprox a ha k))

theorem closedLogNoiseSet_measurable (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    MeasurableSet (closedLogNoiseSet θ a ha) :=
  MeasurableSet.iInter fun k => (canonicalLogNoiseFrom_measurableEmbedding θ (strictLogRowApprox a ha k)).measurableSet_range

theorem closedLogNoiseSet_full (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    ∀ᵐ w ∂logWienerPathMeasure n, w ∈ closedLogNoiseSet θ a ha := by
  simp only [closedLogNoiseSet, mem_iInter]
  apply ae_all_iff.mpr
  intro k
  have h := canonicalLogNoiseLaw_ae_realizable θ (strictLogRowApprox a ha k)
  change ∀ᵐ w ∂(strictLogPathMeasure θ (strictLogRowApprox a ha k)).map (canonicalLogNoisePath θ), _ at h
  rwa [canonicalLogNoisePath_map] at h

abbrev ClosedLogNoiseSpace (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) := closedLogNoiseSet θ a ha

def closedLogNoiseMeasure (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) : Measure (ClosedLogNoiseSpace θ a ha) :=
  (logWienerPathMeasure n).comap Subtype.val

theorem closedLogNoiseMeasure_preserving (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    MeasurePreserving (Subtype.val : ClosedLogNoiseSpace θ a ha → LogRowPath n)
      (closedLogNoiseMeasure θ a ha) (logWienerPathMeasure n) :=
  fullMeasureTrace_inclusion _ _ (closedLogNoiseSet_measurable θ a ha) (closedLogNoiseSet_full θ a ha)

instance closedLogNoiseMeasure_probability (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    IsProbabilityMeasure (closedLogNoiseMeasure θ a ha) :=
  (closedLogNoiseMeasure_preserving θ a ha).hasLaw.isProbabilityMeasure

def closedLogApproxPath (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ)
    (w : ClosedLogNoiseSpace θ a ha) : LogRowPath n :=
  (totalCanonicalLogReadout θ (strictLogRowApprox a ha k) w.val).val.val

theorem closedLogApproxPath_measurable (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) :
    Measurable (closedLogApproxPath θ a ha k) :=
  measurable_subtype_coe.comp (measurable_subtype_coe.comp
    ((totalCanonicalLogReadout_measurable θ (strictLogRowApprox a ha k)).comp measurable_subtype_coe))

@[simp] theorem closedLogApproxPath_initial (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ)
    (w : ClosedLogNoiseSpace θ a ha) : closedLogApproxPath θ a ha k w 0 = (strictLogRowApprox a ha k).val :=
  (totalCanonicalLogReadout θ (strictLogRowApprox a ha k) w.val).property

theorem closedLogApproxPath_dist_le (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) (k l : ℕ) (t : Time) :
    dist (closedLogApproxPath θ a ha k w t) (closedLogApproxPath θ a ha l w t) ≤
      Real.sqrt (∑ i, ((strictLogRowApprox a ha k).val i - (strictLogRowApprox a ha l).val i)^2) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  exact totalCanonicalLogReadout_coordinate_bound θ (strictLogRowApprox a ha k) (strictLogRowApprox a ha l)
    (mem_iInter.mp w.property k) (mem_iInter.mp w.property l) t i

theorem closedLogApproxPath_uniformCauchy (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) :
    UniformCauchySeqOn (fun k t => closedLogApproxPath θ a ha k w t) atTop Set.univ := by
  have hc : CauchySeq (fun k => WithLp.toLp 2 (strictLogRowApprox a ha k).val) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp (strictLogRowApprox_tendsto a ha)).cauchySeq
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N, fun k hk l hl t _ => (closedLogApproxPath_dist_le θ a ha w k l t).trans_lt ?_⟩
  simpa only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, PiLp.toLp_apply] using hN k hk l hl

/-- Every common-noise sequence has a continuous limit, uniformly on the
whole nonnegative half-line and hence in the compact-open topology. -/
theorem closedLogApproxPath_exists_limit (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) :
    ∃ p : LogRowPath n,
      TendstoUniformly (fun k t => closedLogApproxPath θ a ha k w t) p atTop ∧
      Tendsto (fun k => closedLogApproxPath θ a ha k w) atTop (𝓝 p) := by
  have hc := closedLogApproxPath_uniformCauchy θ a ha w
  have he (t : Time) : ∃ z, Tendsto (fun k => closedLogApproxPath θ a ha k w t) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ t))
  let f (t : Time) := Classical.choose (he t)
  have hpoint (t : Time) : Tendsto (fun k => closedLogApproxPath θ a ha k w t) atTop (𝓝 (f t)) :=
    Classical.choose_spec (he t)
  have hu : TendstoUniformly (fun k t => closedLogApproxPath θ a ha k w t) f atTop :=
    (tendstoUniformlyOn_univ).mp (hc.tendstoUniformlyOn_of_tendsto (fun t _ => hpoint t))
  let p : LogRowPath n := ⟨f, hu.continuous (Filter.Eventually.of_forall fun k => (closedLogApproxPath θ a ha k w).continuous).frequently⟩
  refine ⟨p, hu, ?_⟩
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro S _
  exact hu.tendstoUniformlyOn

def closedLogLimitPath (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) : LogRowPath n :=
  Classical.choose (closedLogApproxPath_exists_limit θ a ha w)

theorem closedLogLimitPath_uniform (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) :
    TendstoUniformly (fun k t => closedLogApproxPath θ a ha k w t) (closedLogLimitPath θ a ha w) atTop :=
  (Classical.choose_spec (closedLogApproxPath_exists_limit θ a ha w)).1

theorem closedLogLimitPath_tendsto (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) :
    Tendsto (fun k => closedLogApproxPath θ a ha k w) atTop (𝓝 (closedLogLimitPath θ a ha w)) :=
  (Classical.choose_spec (closedLogApproxPath_exists_limit θ a ha w)).2

theorem closedLogLimitPath_measurable (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    Measurable (closedLogLimitPath θ a ha) :=
  measurable_of_tendsto_metrizable (closedLogApproxPath_measurable θ a ha) (tendsto_pi_nhds.mpr (closedLogLimitPath_tendsto θ a ha))

@[simp] theorem closedLogLimitPath_initial (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) : closedLogLimitPath θ a ha w 0 = a := by
  have h := (continuous_eval_const 0).tendsto _ |>.comp (closedLogLimitPath_tendsto θ a ha w)
  simp only [Function.comp_def, closedLogApproxPath_initial] at h
  exact tendsto_nhds_unique h (strictLogRowApprox_tendsto a ha)

theorem closedLogLimitPath_monotone (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) (t : Time) : Monotone (closedLogLimitPath θ a ha w t) := by
  intro i j hij
  have hpoint := (closedLogLimitPath_uniform θ a ha w).tendsto_at t
  have hi := (continuous_apply i).tendsto _ |>.comp hpoint
  have hj := (continuous_apply j).tendsto _ |>.comp hpoint
  apply le_of_tendsto_of_tendsto hi hj
  exact Filter.Eventually.of_forall fun k =>
    (totalCanonicalLogReadout θ (strictLogRowApprox a ha k) w.val).val.property t |>.monotone hij

/-- The continuous global path law entering from a weakly increasing real
logarithmic row. It remains in the closed increasing chamber. -/
def closedLogPathProbability (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) : ProbabilityMeasure (LogRowPath n) :=
  ⟨(closedLogNoiseMeasure θ a ha).map (closedLogLimitPath θ a ha), by infer_instance⟩

theorem isClosed_monotoneLogPaths :
    IsClosed {p : LogRowPath n | ∀ t : Time, Monotone (p t)} := by
  change IsClosed {p : LogRowPath n | ∀ t : Time, ∀ i j, i ≤ j → p t i ≤ p t j}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le ((continuous_apply i).comp (continuous_eval_const t))
    ((continuous_apply j).comp (continuous_eval_const t))

theorem closedLogPathProbability_start (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    ∀ᵐ p ∂(closedLogPathProbability θ a ha : Measure (LogRowPath n)), p 0 = a := by
  apply (ae_map_iff (closedLogLimitPath_measurable θ a ha).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
  exact ae_of_all _ (closedLogLimitPath_initial θ a ha)

theorem closedLogPathProbability_monotone (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    ∀ᵐ p ∂(closedLogPathProbability θ a ha : Measure (LogRowPath n)), ∀ t : Time, Monotone (p t) := by
  apply (ae_map_iff (closedLogLimitPath_measurable θ a ha).aemeasurable
    isClosed_monotoneLogPaths.measurableSet).mpr
  exact ae_of_all _ (closedLogLimitPath_monotone θ a ha)

/-- The strict actual law viewed in the common ambient compact-open space. -/
def strictLogAmbientPathProbability (θ : ℝ) (x : StrictY n) : ProbabilityMeasure (LogRowPath n) :=
  ⟨(strictLogPathMeasure θ x).map Subtype.val, by infer_instance⟩

theorem totalCanonicalLogReadout_ambient_law (θ : ℝ) (x : StrictY n) :
    (logWienerPathMeasure n).map (fun b => (totalCanonicalLogReadout θ x b).val.val) =
      (strictLogPathMeasure θ x).map Subtype.val := by
  have h := congrArg (fun μ : Measure (StrictLogPathSpace n) => μ.map (Subtype.val : StrictLogPathSpace n → LogRowPath n))
    (canonicalLogNoiseLaw_readout θ x)
  have hm : Measurable (fun b : LogRowPath n => (totalCanonicalLogReadout θ x b).val) :=
    measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ x)
  rw [canonicalLogNoiseLaw, canonicalLogNoisePath_map,
    Measure.map_map measurable_subtype_coe hm] at h
  exact h

theorem closedLogApproxPath_law (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) :
    (closedLogNoiseMeasure θ a ha).map (closedLogApproxPath θ a ha k) =
      (strictLogPathMeasure θ (strictLogRowApprox a ha k)).map Subtype.val := by
  let x := strictLogRowApprox a ha k
  let f (b : LogRowPath n) := (totalCanonicalLogReadout θ x b).val.val
  have hf : Measurable f := measurable_subtype_coe.comp
    (measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ x))
  have h := congrArg (fun μ : Measure (LogRowPath n) => μ.map f) (closedLogNoiseMeasure_preserving θ a ha).map_eq
  rw [Measure.map_map hf measurable_subtype_coe] at h
  exact h.trans (totalCanonicalLogReadout_ambient_law θ x)

/-- The actual strict finite Doob path laws converge weakly to the closed
entry law on the compact-open continuous-path space. -/
theorem strictLogRowApprox_pathLaw_tendsto (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    Tendsto (fun k => strictLogAmbientPathProbability θ (strictLogRowApprox a ha k)) atTop
      (𝓝 (closedLogPathProbability θ a ha)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmean (k : ℕ) :
      (∫ p, f p ∂(strictLogPathMeasure θ (strictLogRowApprox a ha k)).map Subtype.val) =
        ∫ w, f (closedLogApproxPath θ a ha k w) ∂closedLogNoiseMeasure θ a ha := by
    rw [← closedLogApproxPath_law θ a ha k]
    exact integral_map (closedLogApproxPath_measurable θ a ha k).aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun k => ∫ p, f p ∂(strictLogPathMeasure θ (strictLogRowApprox a ha k)).map Subtype.val) atTop
    (𝓝 (∫ p, f p ∂(closedLogNoiseMeasure θ a ha).map (closedLogLimitPath θ a ha)))
  simp_rw [hmean]
  rw [integral_map (closedLogLimitPath_measurable θ a ha).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (closedLogApproxPath_measurable θ a ha k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · exact ae_of_all _ fun w => f.continuous.continuousAt.tendsto.comp (closedLogLimitPath_tendsto θ a ha w)

theorem continuous_strictLogAmbientPathProbability (θ : ℝ) (n : ℕ) :
    Continuous (strictLogAmbientPathProbability θ : StrictY n → ProbabilityMeasure (LogRowPath n)) := by
  change Continuous (fun x => (strictLogPathProbability θ x).map (Subtype.val : StrictLogPathSpace n → LogRowPath n))
  exact (ProbabilityMeasure.continuous_map continuous_subtype_val).comp (continuous_strictLogPathProbability θ n)

/-- The closed entry construction extends the already checked strict law. -/
theorem closedLogPathProbability_eq_strict (θ : ℝ) (x : StrictY n) :
    closedLogPathProbability θ x.val x.property.monotone = strictLogAmbientPathProbability θ x := by
  have h := (continuous_strictLogAmbientPathProbability θ n).continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr (strictLogRowApprox_tendsto x.val x.property.monotone))
  exact tendsto_nhds_unique (strictLogRowApprox_pathLaw_tendsto θ x.val x.property.monotone) h

/-- The closed increasing real logarithmic chamber. -/
abbrev ClosedLogRow (n : ℕ) := {a : Fin n → ℝ // Monotone a}

def closedLogMonotonePath (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) : Path (ClosedLogRow n) :=
  ⟨fun t => ⟨closedLogLimitPath θ a ha w t, closedLogLimitPath_monotone θ a ha w t⟩,
    (closedLogLimitPath θ a ha w).continuous.subtype_mk _⟩

/-- Reversal and exponentiation carry tied real logarithmic rows to tied,
strictly positive decreasing physical rows. -/
def closedExpReverseRow (a : ClosedLogRow n) : WPlus n :=
  ⟨fun i => Real.exp (a.val i.rev),
    fun _ _ hij => Real.exp_le_exp.mpr (a.property (Fin.rev_le_rev.mpr hij)),
    fun _ => (Real.exp_pos _).le⟩

theorem closedExpReverseRow_continuous : Continuous (closedExpReverseRow (n := n)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => Real.continuous_exp.comp ((continuous_apply i.rev).comp continuous_subtype_val)

/-- Actual continuous physical path entering from a positive row with
possible ties, read from the common-noise logarithmic limit. -/
def closedPositivePath (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) : Path (WPlus n) :=
  (⟨closedExpReverseRow, closedExpReverseRow_continuous⟩ : C(ClosedLogRow n, WPlus n)).comp
    (closedLogMonotonePath θ a ha w)

theorem closedPositivePath_measurable (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    Measurable (closedPositivePath θ a ha) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  exact Real.continuous_exp.measurable.comp ((measurable_pi_apply i.rev).comp
    ((ContinuousMap.measurable_eval t).comp (closedLogLimitPath_measurable θ a ha)))

@[simp] theorem closedPositivePath_initial (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) : closedPositivePath θ a ha w 0 = closedExpReverseRow ⟨a, ha⟩ := by
  apply Subtype.ext
  funext i
  change Real.exp (closedLogLimitPath θ a ha w 0 i.rev) = Real.exp (a i.rev)
  rw [closedLogLimitPath_initial]

theorem closedPositivePath_positive (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) (t : Time) (i : Fin n) :
    0 < (closedPositivePath θ a ha w t).val i := Real.exp_pos _

def closedPositivePathProbability (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) : PathLaw (WPlus n) :=
  ⟨(closedLogNoiseMeasure θ a ha).map (closedPositivePath θ a ha), by infer_instance⟩

theorem closedPositivePathProbability_start (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    startsAt (closedPositivePathProbability θ a ha) (closedExpReverseRow ⟨a, ha⟩) := by
  apply (ae_map_iff (closedPositivePath_measurable θ a ha).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
  exact ae_of_all _ (closedPositivePath_initial θ a ha)

def closedPositiveApproxPath (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ)
    (w : ClosedLogNoiseSpace θ a ha) : Path (WPlus n) :=
  expReverseLogPath (strictLogPath (totalCanonicalLogReadout θ (strictLogRowApprox a ha k) w.val).val)

theorem closedPositiveApproxPath_measurable (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) :
    Measurable (closedPositiveApproxPath θ a ha k) :=
  (measurable_expReverseLogPath n).comp (strictLogPath_measurable.comp
    (measurable_subtype_coe.comp ((totalCanonicalLogReadout_measurable θ (strictLogRowApprox a ha k)).comp measurable_subtype_coe)))

/-- Continuity of exponentiation and reversal sends the coupled log path
limit to a compact-open limit in the physical closed chamber. -/
theorem closedPositiveApproxPath_tendsto (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a)
    (w : ClosedLogNoiseSpace θ a ha) :
    Tendsto (fun k => closedPositiveApproxPath θ a ha k w) atTop (𝓝 (closedPositivePath θ a ha w)) := by
  let R : C((Fin n → ℝ), (Fin n → ℝ)) :=
    ⟨fun z i => Real.exp (z i.rev), continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i.rev)⟩
  let e : C(WPlus n, Fin n → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal
  have h := (ContinuousMap.continuous_postcomp R).tendsto _ |>.comp (closedLogLimitPath_tendsto θ a ha w)
  apply (ContinuousMap.isEmbedding_postcomp e he).tendsto_nhds_iff.mpr
  change Tendsto (fun k => R.comp (closedLogApproxPath θ a ha k w)) atTop
    (𝓝 (R.comp (closedLogLimitPath θ a ha w)))
  exact h

theorem totalCanonicalLogReadout_positive_law (θ : ℝ) (x : StrictY n) :
    (logWienerPathMeasure n).map (fun b => expReverseLogPath (strictLogPath (totalCanonicalLogReadout θ x b).val)) =
      (strictCanonicalPhysicalLaw θ x : Measure (Path (WPlus n))) := by
  let f (p : StrictLogPathSpace n) := expReverseLogPath (strictLogPath p)
  have hf : Measurable f := (measurable_expReverseLogPath n).comp strictLogPath_measurable
  have hm : Measurable (fun b : LogRowPath n => (totalCanonicalLogReadout θ x b).val) :=
    measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ x)
  have h := congrArg (fun μ : Measure (StrictLogPathSpace n) => μ.map f) (canonicalLogNoiseLaw_readout θ x)
  rw [canonicalLogNoiseLaw, canonicalLogNoisePath_map, Measure.map_map hf hm] at h
  exact h

theorem closedPositiveApproxPath_law (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) (k : ℕ) :
    (closedLogNoiseMeasure θ a ha).map (closedPositiveApproxPath θ a ha k) =
      (strictCanonicalPhysicalLaw θ (strictLogRowApprox a ha k) : Measure (Path (WPlus n))) := by
  let x := strictLogRowApprox a ha k
  let f (b : LogRowPath n) := expReverseLogPath (strictLogPath (totalCanonicalLogReadout θ x b).val)
  have hf : Measurable f := (measurable_expReverseLogPath n).comp (strictLogPath_measurable.comp
    (measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ x)))
  have h := congrArg (fun μ : Measure (LogRowPath n) => μ.map f) (closedLogNoiseMeasure_preserving θ a ha).map_eq
  rw [Measure.map_map hf measurable_subtype_coe] at h
  exact h.trans (totalCanonicalLogReadout_positive_law θ x)

/-- The actual strict physical weak-SDE laws converge as continuous path
probabilities to the constructed positive entry law with ties allowed. -/
theorem strictLogRowApprox_positivePathLaw_tendsto (θ : ℝ) (a : Fin n → ℝ) (ha : Monotone a) :
    Tendsto (fun k => strictCanonicalPhysicalLaw θ (strictLogRowApprox a ha k)) atTop
      (𝓝 (closedPositivePathProbability θ a ha)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmean (k : ℕ) :
      (∫ p, f p ∂(strictCanonicalPhysicalLaw θ (strictLogRowApprox a ha k) : Measure (Path (WPlus n)))) =
        ∫ w, f (closedPositiveApproxPath θ a ha k w) ∂closedLogNoiseMeasure θ a ha := by
    rw [← closedPositiveApproxPath_law θ a ha k]
    exact integral_map (closedPositiveApproxPath_measurable θ a ha k).aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun k => ∫ p, f p ∂(strictCanonicalPhysicalLaw θ (strictLogRowApprox a ha k) : Measure (Path (WPlus n)))) atTop
    (𝓝 (∫ p, f p ∂(closedLogNoiseMeasure θ a ha).map (closedPositivePath θ a ha)))
  simp_rw [hmean]
  rw [integral_map (closedPositivePath_measurable θ a ha).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (closedPositiveApproxPath_measurable θ a ha k)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun w => f.norm_coe_le_norm _
  · exact ae_of_all _ fun w => f.continuous.continuousAt.tendsto.comp (closedPositiveApproxPath_tendsto θ a ha w)

end GLNSpde
