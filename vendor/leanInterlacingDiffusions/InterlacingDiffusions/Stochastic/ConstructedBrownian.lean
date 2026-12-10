module

public import InterlacingDiffusions.Stochastic.GaussianSchauderKernel
public import Mathlib.Probability.BrownianMotion.Basic

/-! An actual real Brownian motion on the constructed countable Gaussian
probability space. The unit Schauder Gaussian process is converted to an
all-time process by the Brownian-bridge time change t/(1+t). No Brownian
existence or covariance premise is supplied. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

/-- Actual finite-time map into the unit interval. -/
def brownianBridgeTime (t : ℝ≥0) : ℝ := (t : ℝ) / (1 + (t : ℝ))

theorem brownianBridgeTime_mem_unit (t : ℝ≥0) : brownianBridgeTime t ∈ Icc (0 : ℝ) 1 := by
  unfold brownianBridgeTime
  constructor
  · positivity
  · exact (div_le_one (by positivity : 0 < 1 + (t : ℝ))).mpr (by linarith)

theorem brownianBridgeTime_mono : Monotone brownianBridgeTime := by
  intro s t hst
  unfold brownianBridgeTime
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + (s : ℝ)) (by positivity : 0 < 1 + (t : ℝ))).mpr
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  nlinarith

theorem continuous_brownianBridgeTime : Continuous brownianBridgeTime := by
  unfold brownianBridgeTime
  exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
    (fun t : ℝ≥0 => ne_of_gt (by positivity : 0 < 1 + (t : ℝ)))

/-- Literal all-time Brownian candidate from the actual unit Schauder process.
The unit endpoint supplies the Brownian bridge correction. -/
def constructedBrownian (t : ℝ≥0) (ω : GaussianSequenceSample) : ℝ :=
  (1 + (t : ℝ)) * gaussianSchauderSeries (brownianBridgeTime t) ω -
    (t : ℝ) * gaussianSchauderSeries 1 ω

theorem measurable_constructedBrownian (t : ℝ≥0) : Measurable (constructedBrownian t) :=
  (measurable_const.mul (measurable_gaussianSchauderSeries _)).sub
    (measurable_const.mul (measurable_gaussianSchauderSeries _))

theorem constructedBrownian_continuous :
    ∀ᵐ ω ∂gaussianSequenceMeasure, Continuous (fun t => constructedBrownian t ω) := by
  filter_upwards [gaussianSchauderSeries_continuous] with ω hω
  exact ((continuous_const.add continuous_subtype_val).mul
    (hω.comp continuous_brownianBridgeTime)).sub (continuous_subtype_val.mul continuous_const)

/-- Finite-dimensional Gaussianity is inherited through actual finite linear
functionals of the unit Schauder process, including the endpoint correction. -/
theorem constructedBrownian_isGaussianProcess :
    IsGaussianProcess constructedBrownian gaussianSequenceMeasure := by
  apply gaussianSchauderSeries_isGaussianProcess.of_isGaussianProcess
  intro t
  let I : Finset ℝ := {brownianBridgeTime t, 1}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    (1 + (t : ℝ)) • ContinuousLinearMap.proj ⟨brownianBridgeTime t, by simp [I]⟩ -
      (t : ℝ) • ContinuousLinearMap.proj ⟨1, by simp [I]⟩
  refine ⟨I, L, ?_⟩
  intro ω
  simp [constructedBrownian, L, Finset.restrict_def]

/-- Actual centering of the all-time constructed process. -/
theorem integral_constructedBrownian (t : ℝ≥0) :
    (∫ ω, constructedBrownian t ω ∂gaussianSequenceMeasure) = 0 := by
  unfold constructedBrownian
  rw [integral_sub
    ((gaussianSchauderSeries_isGaussianProcess.hasGaussianLaw_eval _).integrable.const_mul _)
    ((gaussianSchauderSeries_isGaussianProcess.hasGaussianLaw_eval _).integrable.const_mul _),
    integral_const_mul, integral_const_mul, integral_gaussianSchauderSeries, integral_gaussianSchauderSeries]
  ring

/-- Exact all-time Brownian covariance, derived from the proved unit-square
Schauder covariance and the literal bridge time change. -/
theorem covariance_constructedBrownian_of_le (s t : ℝ≥0) (hst : s ≤ t) :
    cov[constructedBrownian s, constructedBrownian t; gaussianSequenceMeasure] = (s : ℝ) := by
  unfold constructedBrownian
  rw [covariance_fun_sub_fun_sub
    ((gaussianSchauderSeries_memLp _ 2 (by simp)).const_mul _)
    ((gaussianSchauderSeries_memLp 1 2 (by simp)).const_mul _)
    ((gaussianSchauderSeries_memLp _ 2 (by simp)).const_mul _)
    ((gaussianSchauderSeries_memLp 1 2 (by simp)).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hs := brownianBridgeTime_mem_unit s
  have ht := brownianBridgeTime_mem_unit t
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [covariance_gaussianSchauderSeries_unit hs ht,
    covariance_gaussianSchauderSeries_unit hs h1,
    covariance_gaussianSchauderSeries_unit h1 ht,
    covariance_gaussianSchauderSeries_unit h1 h1,
    min_eq_left (brownianBridgeTime_mono hst), min_eq_left hs.2, min_eq_right ht.2, min_self]
  unfold brownianBridgeTime
  field_simp [show 1 + (s : ℝ) ≠ 0 by positivity, show 1 + (t : ℝ) ≠ 0 by positivity]
  ring

/-- Actual scalar Brownian existence, with its finite-dimensional laws and AE
continuous paths proved from the countable Gaussian construction. -/
theorem constructedBrownian_isBrownianReal :
    IsBrownianReal constructedBrownian gaussianSequenceMeasure := by
  exact ⟨constructedBrownian_isGaussianProcess.isPreBrownianReal_of_covariance
    integral_constructedBrownian covariance_constructedBrownian_of_le,
    constructedBrownian_continuous⟩

/-- An explicit Brownian witness on an actual probability space; no Brownian
or continuous-realization existence input remains. -/
theorem exists_constructedBrownian :
    ∃ B : ℝ≥0 → GaussianSequenceSample → ℝ, IsBrownianReal B gaussianSequenceMeasure :=
  ⟨constructedBrownian, constructedBrownian_isBrownianReal⟩

end InterlacingDiffusions.Stochastic
