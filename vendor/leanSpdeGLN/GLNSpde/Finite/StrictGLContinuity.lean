module

public import GLNSpde.Finite.StrictGLSDE
public import GLNSpde.Finite.LogDoobPathwise
import MatrixBougerol.PicardLawTransportBrownian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-! Coupling the strict finite laws through their canonical common Brownian
noise. The path laws are continuous in the initial strict row for the
compact-open topology. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open MatrixBougerol.PicardLawTransportBrownian
open scoped NNReal ENNReal Topology BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

def referenceLogNoisePath (n : ℕ) (ω : ConstructedLogBrownianSpace n) : LogRowPath n :=
  ⟨fun t i => constructedLogBrownianDriver n i t ω,
    continuous_pi fun i => constructedLogBrownianDriver_continuous n i ω⟩

private theorem measurable_referenceLogNoisePath (n : ℕ) :
    Measurable (referenceLogNoisePath n) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => Measurable.of_eval fun i =>
    ((constructedLogBrownianDriver_adapted n i t).mono
      ((constructedLogBrownianFiltration n).le t)).measurable

/-- The common compact-open path law of the finite independent canonical
Brownian drivers, with no starting-row or parameter dependence. -/
def logWienerPathMeasure (n : ℕ) : Measure (LogRowPath n) :=
  (constructedLogBrownianMeasure n).map (referenceLogNoisePath n)

instance logWienerPathMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (logWienerPathMeasure n) := by
  unfold logWienerPathMeasure
  infer_instance

/-- Read the finite real Brownian family as one continuous vector path. -/
def jointBrownianLogPath {Ω : Type} (B : Fin n → Ω → Path ℝ) (ω : Ω) : LogRowPath n :=
  ⟨fun t i => B i ω t, continuous_pi fun i => (B i ω).continuous⟩

theorem measurable_jointBrownianLogPath {Ω : Type} [MeasurableSpace Ω]
    {B : Fin n → Ω → Path ℝ} (hB : ∀ i, Measurable (B i)) :
    Measurable (jointBrownianLogPath B) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval t).comp (hB i)

theorem jointBrownianLogPath_map {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) :
    P.map (jointBrownianLogPath B) = logWienerPathMeasure n := by
  have hm (i : Fin n) (t : Time) : Measurable (fun ω => B i ω t) :=
    (ContinuousMap.measurable_eval t).comp (hB.1 i)
  have hind : iIndepFun (fun i ω t => B i ω t) P :=
    hB.2.1.comp (fun _ p t => p t) (fun _ => Measurable.of_eval ContinuousMap.measurable_eval)
  have hlaw := brownian_family_identDistrib
    (P := P) (Q := constructedLogBrownianMeasure n)
    (B := fun i t ω => B i ω t) (C := constructedLogBrownianDriver n)
    (fun i => (hB.2.2.1 i).toIsPreBrownianReal)
    (fun i => (constructedLogBrownianDriver_brownian n i).toIsPreBrownianReal)
    hm (fun i t => ((constructedLogBrownianDriver_adapted n i t).mono
      ((constructedLogBrownianFiltration n).le t)).measurable)
    hind (constructedLogBrownianDriver_independent n)
  let tr (b : Fin n → Time → ℝ) : Time → Fin n → ℝ := fun t i => b i t
  have htr : Measurable tr := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    (measurable_pi_apply t).comp (measurable_pi_apply i)
  exact map_logRowPath_eq_of_eval_map_eq (measurable_jointBrownianLogPath hB.1)
    (measurable_referenceLogNoisePath n) (hlaw.comp htr).map_eq

theorem canonicalLogNoisePath_map (θ : ℝ) (x : StrictY n) :
    (strictLogPathMeasure θ x).map (canonicalLogNoisePath θ) = logWienerPathMeasure n :=
  jointBrownianLogPath_map (strictCanonicalLogDriver_isBrownianFamily θ x)

theorem logWienerPathMeasure_ae_realizable (θ : ℝ) (x : StrictY n) :
    ∀ᵐ w ∂logWienerPathMeasure n, w ∈ range (canonicalLogNoiseFrom θ x) := by
  have h := canonicalLogNoiseLaw_ae_realizable θ x
  rw [canonicalLogNoiseLaw, canonicalLogNoisePath_map θ x] at h
  exact h

/-- The same canonical Brownian path contracts any two strictly ordered
solutions, simultaneously at every time. -/
theorem totalCanonicalLogReadout_dist_le (θ : ℝ) (x y : StrictY n) (w : LogRowPath n)
    (hx : w ∈ range (canonicalLogNoiseFrom θ x)) (hy : w ∈ range (canonicalLogNoiseFrom θ y))
    (t : Time) :
    dist ((totalCanonicalLogReadout θ x w).val.val t) ((totalCanonicalLogReadout θ y w).val.val t) ≤
      Real.sqrt (∑ j, (x.val j - y.val j) ^ 2) := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  exact totalCanonicalLogReadout_coordinate_bound θ x y hx hy t j

def strictLogPathProbability (θ : ℝ) (x : StrictY n) : ProbabilityMeasure (StrictLogPathSpace n) :=
  ⟨strictLogPathMeasure θ x, inferInstance⟩

/-- Weak continuity of the entire global strict log path law, from the
common-noise contraction and compact-open convergence of the readouts. -/
theorem continuous_strictLogPathProbability (θ : ℝ) (n : ℕ) :
    Continuous (strictLogPathProbability θ : StrictY n → ProbabilityMeasure (StrictLogPathSpace n)) := by
  rw [continuous_iff_seqContinuous]
  intro x a hx
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let W := logWienerPathMeasure n
  let P (y : StrictY n) (w : LogRowPath n) := (totalCanonicalLogReadout θ y w).val
  have hm (y : StrictY n) : Measurable (P y) :=
    measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ y)
  have hmean (y : StrictY n) : (∫ p, f p ∂strictLogPathMeasure θ y) = ∫ w, f (P y w) ∂W := by
    have h := canonicalLogNoiseLaw_readout θ y
    rw [canonicalLogNoiseLaw, canonicalLogNoisePath_map θ y] at h
    rw [← h]
    exact integral_map (hm y).aemeasurable f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun k => ∫ p, f p ∂strictLogPathMeasure θ (x k)) atTop
    (𝓝 (∫ p, f p ∂strictLogPathMeasure θ a))
  simp_rw [hmean]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun k => (f.continuous.measurable.comp (hm (x k))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun k => ae_of_all _ fun w => f.norm_coe_le_norm _
  · filter_upwards [ae_all_iff.mpr (fun k => logWienerPathMeasure_ae_realizable θ (x k)),
      logWienerPathMeasure_ae_realizable θ a] with w hw ha
    apply f.continuous.continuousAt.tendsto.comp
    apply tendsto_subtype_rng.mpr
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro S _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hd : Tendsto (fun k => Real.sqrt (∑ j, ((x k).val j - a.val j) ^ 2)) atTop (𝓝 0) := by
      have hc : Continuous (fun y : StrictY n => Real.sqrt (∑ j, (y.val j - a.val j) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
          (((continuous_apply j).comp continuous_subtype_val).sub continuous_const).pow _)
      simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hx
    filter_upwards [hd.eventually_lt_const hε] with k hk t _
    rw [dist_comm]
    exact (totalCanonicalLogReadout_dist_le θ (x k) a w (hw k) ha t).trans_lt hk

theorem continuous_strictLogPath (n : ℕ) :
    Continuous (strictLogPath (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : StrictLogPathSpace n × Time => strictLogPathEval q.2 q.1)
  exact (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

private theorem continuous_expReverseLogPath (n : ℕ) :
    Continuous (expReverseLogPath (n := n)) :=
  ContinuousMap.continuous_postcomp _

/-- Strict initial states have continuous global physical path laws in the
paper's compact-open topology, including the initial time. -/
theorem continuous_strictGLFiniteLaw (θ : ℝ) (n : ℕ) :
    Continuous (strictGLFiniteLaw θ : StrictWPlus n → PathLaw (WPlus n)) := by
  let J : StrictLogPathSpace n → Path (WPlus n) := fun p => expReverseLogPath (strictLogPath p)
  have hJ : Continuous J := (continuous_expReverseLogPath n).comp (continuous_strictLogPath n)
  exact (ProbabilityMeasure.continuous_map hJ).comp
    ((continuous_strictLogPathProbability θ n).comp (positiveLogChamberHomeomorph n).symm.continuous)

end GLNSpde
