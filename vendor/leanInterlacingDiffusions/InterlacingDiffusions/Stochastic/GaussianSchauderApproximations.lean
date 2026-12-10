module

public import InterlacingDiffusions.Stochastic.GaussianSchauderSeries
public import InterlacingDiffusions.Stochastic.CenteredGaussianLimit
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Actual Gaussian finite approximations and Gaussian law of the constructed
continuous Schauder series. Gaussianity is proved for every finite joint law,
using all continuous linear combinations, not only scalar evaluations.
The unit-interval min(s,t) covariance identity is a separate open edge. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

/-- The actual infinite Gaussian coefficient sequence is a Gaussian process. -/
theorem gaussianCoordinate_isGaussianProcess :
    IsGaussianProcess gaussianCoordinate gaussianSequenceMeasure where
  hasGaussianLaw I := (gaussianCoordinate_iIndepFun.restrict I).hasGaussianLaw
    (fun i => gaussianCoordinate_hasGaussianLaw i)

theorem dyadicGaussianIndex_lt {N m : ℕ} (hm : m < N) (k : Fin (2 ^ m)) :
    dyadicGaussianIndex m k < 2 ^ N := by
  calc
    _ < 2 ^ m + 2 ^ m := Nat.add_lt_add_left k.isLt _
    _ = 2 ^ (m + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hm)

/-- The actual finite linear functional producing a Schauder approximation
from its first 2^N Gaussian coordinates. -/
def gaussianSchauderPartialFunctional (N : ℕ) (t : ℝ) :
    ((Finset.range (2 ^ N)) → ℝ) →L[ℝ] ℝ :=
  t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset.range (2 ^ N) => ℝ) ⟨0, Finset.mem_range.mpr (by positivity)⟩ +
    ∑ m : Finset.range N, schauderAmplitude m •
      (∑ k : Fin (2 ^ (m : ℕ)), schauderHat ((2 : ℝ) ^ (m : ℕ) * t - k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset.range (2 ^ N) => ℝ) ⟨dyadicGaussianIndex m k,
          Finset.mem_range.mpr (dyadicGaussianIndex_lt (Finset.mem_range.mp m.property) k)⟩)

theorem gaussianSchauderPartialFunctional_apply (N : ℕ) (t : ℝ) (ω : GaussianSequenceSample) :
    gaussianSchauderPartial N t ω =
      gaussianSchauderPartialFunctional N t ((Finset.range (2 ^ N)).restrict
        (fun i => gaussianCoordinate i ω)) := by
  simp only [gaussianSchauderPartialFunctional, gaussianSchauderPartial,
    gaussianSchauderLevel, add_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.restrict_def]
  rw [← Finset.sum_coe_sort (Finset.range N) (fun m => schauderAmplitude m *
    ∑ k : Fin (2 ^ m), gaussianCoordinate (dyadicGaussianIndex m k) ω *
      schauderHat ((2 : ℝ) ^ m * t - k))]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- All finite approximations, jointly across times and approximation levels,
are actual finite linear transforms of the constructed Gaussian sequence. -/
theorem gaussianSchauderApproximation_isGaussianProcess :
    IsGaussianProcess (fun p : ℕ × ℝ => gaussianSchauderPartial p.1 p.2)
      gaussianSequenceMeasure := by
  apply gaussianCoordinate_isGaussianProcess.of_isGaussianProcess
  intro p
  exact ⟨Finset.range (2 ^ p.1), gaussianSchauderPartialFunctional p.1 p.2,
    gaussianSchauderPartialFunctional_apply p.1 p.2⟩

theorem integrable_gaussianSchauderLevel (m : ℕ) (t : ℝ) :
    Integrable (gaussianSchauderLevel m t) gaussianSequenceMeasure := by
  unfold gaussianSchauderLevel
  exact (integrable_finsetSum _ (fun (k : Fin (2 ^ m)) _ =>
    (gaussianCoordinate_hasGaussianLaw _).integrable.mul_const _)).const_mul _

theorem integral_gaussianSchauderLevel (m : ℕ) (t : ℝ) :
    (∫ ω, gaussianSchauderLevel m t ω ∂gaussianSequenceMeasure) = 0 := by
  unfold gaussianSchauderLevel
  rw [integral_const_mul, integral_finsetSum _ (fun (k : Fin (2 ^ m)) _ =>
    (gaussianCoordinate_hasGaussianLaw _).integrable.mul_const _)]
  simp only [integral_mul_const, integral_gaussianCoordinate, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-- Every actual finite approximation is centered. -/
theorem integral_gaussianSchauderPartial (N : ℕ) (t : ℝ) :
    (∫ ω, gaussianSchauderPartial N t ω ∂gaussianSequenceMeasure) = 0 := by
  unfold gaussianSchauderPartial
  rw [integral_add ((gaussianCoordinate_hasGaussianLaw 0).integrable.const_mul t)
    (integrable_finsetSum _ (fun m _ => integrable_gaussianSchauderLevel m t)),
    integral_const_mul, integral_gaussianCoordinate,
    integral_finsetSum _ (fun m _ => integrable_gaussianSchauderLevel m t)]
  simp only [mul_zero, integral_gaussianSchauderLevel, Finset.sum_const_zero, add_zero]

/-- The actual continuous Schauder series has Gaussian finite-dimensional
laws. This does not yet identify its covariance with the Brownian kernel. -/
theorem gaussianSchauderSeries_isGaussianProcess :
    IsGaussianProcess gaussianSchauderSeries gaussianSequenceMeasure := by
  constructor
  intro I
  have hY : Measurable (fun ω => I.restrict (gaussianSchauderSeries · ω)) :=
    Measurable.of_eval (fun i => measurable_gaussianSchauderSeries i)
  refine ⟨hY.aemeasurable, isGaussian_of_map_eq_gaussianReal ?_⟩
  intro L
  let X (N : ℕ) (ω : GaussianSequenceSample) := L (I.restrict (gaussianSchauderPartial N · ω))
  let Y (ω : GaussianSequenceSample) := L (I.restrict (gaussianSchauderSeries · ω))
  have hGN (N : ℕ) : HasGaussianLaw
      (fun ω => I.restrict (gaussianSchauderPartial N · ω)) gaussianSequenceMeasure :=
    (gaussianSchauderApproximation_isGaussianProcess.comp_right (fun t : ℝ => (N, t))).hasGaussianLaw I
  have hG (N : ℕ) : HasGaussianLaw (X N) gaussianSequenceMeasure := (hGN N).map L
  have hmean (N : ℕ) : (∫ ω, X N ω ∂gaussianSequenceMeasure) = 0 := by
    rw [L.integral_comp_comm (hGN N).integrable]
    have hzero : (∫ ω, I.restrict (gaussianSchauderPartial N · ω)
        ∂gaussianSequenceMeasure) = 0 := by
      ext i
      rw [eval_integral (fun j => ((hGN N).eval j).integrable)]
      exact integral_gaussianSchauderPartial N i
    rw [hzero, map_zero]
  have hLaw (N : ℕ) : HasLaw (X N)
      (gaussianReal 0 (Var[X N; gaussianSequenceMeasure]).toNNReal) gaussianSequenceMeasure := by
    refine ⟨(hG N).aemeasurable, ?_⟩
    rw [(hG N).map_eq_gaussianReal, hmean]
  have hconv : TendstoInMeasure gaussianSequenceMeasure X atTop Y := by
    apply tendstoInMeasure_of_tendsto_ae (fun N => (hG N).aemeasurable.aestronglyMeasurable)
    filter_upwards [gaussianSchauderPartial_tendsto_all] with ω hω
    exact L.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun i : I => hω i))
  obtain ⟨v, hLv⟩ := centered_gaussian_limit_hasLaw gaussianSequenceMeasure X Y _ hLaw hconv
  refine ⟨0, v, ?_⟩
  rw [Measure.map_map L.measurable hY]
  exact hLv.map_eq

/-- Every actual series evaluation has a centered Gaussian law, with the
variance parameter obtained as the proved limit of actual partial variances. -/
theorem gaussianSchauderSeries_eval_hasLaw (t : ℝ) :
    ∃ v : ℝ≥0, HasLaw (gaussianSchauderSeries t) (gaussianReal 0 v) gaussianSequenceMeasure ∧
      Tendsto (fun N => (Var[gaussianSchauderPartial N t; gaussianSequenceMeasure]).toNNReal)
        atTop (𝓝 v) := by
  have hG (N : ℕ) : HasGaussianLaw (gaussianSchauderPartial N t) gaussianSequenceMeasure :=
    gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_eval (N, t)
  have hLaw (N : ℕ) : HasLaw (gaussianSchauderPartial N t)
      (gaussianReal 0 (Var[gaussianSchauderPartial N t; gaussianSequenceMeasure]).toNNReal)
      gaussianSequenceMeasure := by
    refine ⟨(hG N).aemeasurable, ?_⟩
    rw [(hG N).map_eq_gaussianReal, integral_gaussianSchauderPartial]
  exact centered_gaussian_limit_parameter gaussianSequenceMeasure _ _ _ hLaw
    (gaussianSchauderPartial_tendstoInMeasure t)

/-- Actual centering of the continuous Gaussian series is a conclusion. -/
theorem integral_gaussianSchauderSeries (t : ℝ) :
    (∫ ω, gaussianSchauderSeries t ω ∂gaussianSequenceMeasure) = 0 := by
  obtain ⟨v, hLaw, _⟩ := gaussianSchauderSeries_eval_hasLaw t
  rw [hLaw.integral_eq]
  exact integral_id_gaussianReal

/-- All finite-order moments of every actual series evaluation are finite. -/
theorem gaussianSchauderSeries_memLp (t : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (gaussianSchauderSeries t) p gaussianSequenceMeasure :=
  (gaussianSchauderSeries_isGaussianProcess.hasGaussianLaw_eval t).memLp hp

end InterlacingDiffusions.Stochastic
