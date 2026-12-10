module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! An actual countable supply of independent standard real Gaussians.
The probability measure is the checked countable product, with no existence
hypothesis. This is a foundation for a dyadic Schauder Brownian construction;
no continuous Brownian realization is asserted by this module. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

abbrev GaussianSequenceSample := ℕ → ℝ

/-- Actual product probability carrying all real standard Gaussian coefficients. -/
def gaussianSequenceMeasure : Measure GaussianSequenceSample :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

theorem gaussianSequenceMeasure_probability : IsProbabilityMeasure gaussianSequenceMeasure := by
  unfold gaussianSequenceMeasure
  infer_instance

attribute [local instance] gaussianSequenceMeasure_probability

/-- The actual nth Gaussian coordinate on the countable product sample. -/
def gaussianCoordinate (n : ℕ) (ω : GaussianSequenceSample) : ℝ := ω n

theorem measurable_gaussianCoordinate (n : ℕ) : Measurable (gaussianCoordinate n) :=
  measurable_pi_apply n

theorem gaussianCoordinate_hasLaw (n : ℕ) :
    HasLaw (gaussianCoordinate n) (gaussianReal 0 1) gaussianSequenceMeasure :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n).hasLaw

theorem gaussianCoordinate_iIndepFun : iIndepFun gaussianCoordinate gaussianSequenceMeasure :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

theorem gaussianCoordinate_hasGaussianLaw (n : ℕ) :
    HasGaussianLaw (gaussianCoordinate n) gaussianSequenceMeasure :=
  (gaussianCoordinate_hasLaw n).hasGaussianLaw

theorem gaussianCoordinate_memLp (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (gaussianCoordinate n) p gaussianSequenceMeasure :=
  (gaussianCoordinate_hasGaussianLaw n).memLp hp

theorem integral_gaussianCoordinate (n : ℕ) :
    (∫ ω, gaussianCoordinate n ω ∂gaussianSequenceMeasure) = 0 := by
  rw [(gaussianCoordinate_hasLaw n).integral_eq]
  exact integral_id_gaussianReal

theorem variance_gaussianCoordinate (n : ℕ) :
    Var[gaussianCoordinate n; gaussianSequenceMeasure] = 1 := by
  rw [(gaussianCoordinate_hasLaw n).variance_eq]
  exact variance_id_gaussianReal

/-- Literal finite weighted Gaussian sums, indexed by the actual coefficient
coordinates selected for an approximation. -/
def gaussianFiniteSum (s : Finset ℕ) (a : ℕ → ℝ) (ω : GaussianSequenceSample) : ℝ :=
  ∑ i : s, a i * gaussianCoordinate i ω

theorem measurable_gaussianFiniteSum (s : Finset ℕ) (a : ℕ → ℝ) :
    Measurable (gaussianFiniteSum s a) := by
  unfold gaussianFiniteSum
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_gaussianCoordinate i))

/-- Every finite weighted coefficient approximation has a genuine Gaussian
law; this follows from actual coordinate independence on the product measure. -/
theorem gaussianFiniteSum_hasGaussianLaw (s : Finset ℕ) (a : ℕ → ℝ) :
    HasGaussianLaw (gaussianFiniteSum s a) gaussianSequenceMeasure := by
  have hind := (gaussianCoordinate_iIndepFun.restrict s).comp
    (fun i : s => fun z : ℝ => a i * z) (fun _ => by fun_prop)
  exact hind.hasGaussianLaw_fun_sum (fun i =>
    (gaussianCoordinate_hasGaussianLaw i).fun_smul (a i))

theorem integral_gaussianFiniteSum (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ ω, gaussianFiniteSum s a ω ∂gaussianSequenceMeasure) = 0 := by
  unfold gaussianFiniteSum
  rw [integral_finsetSum _ (fun (i : s) _ => (gaussianCoordinate_hasGaussianLaw i).integrable.const_mul (a i))]
  simp only [integral_const_mul, integral_gaussianCoordinate, mul_zero, Finset.sum_const_zero]

/-- The actual standard Gaussian coordinates have Kronecker-delta covariance. -/
theorem covariance_gaussianCoordinate (i j : ℕ) :
    cov[gaussianCoordinate i, gaussianCoordinate j; gaussianSequenceMeasure] =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [covariance_self (gaussianCoordinate_hasLaw i).aemeasurable, variance_gaussianCoordinate]
    simp
  · rw [(gaussianCoordinate_iIndepFun.indepFun hij).covariance_eq_zero
      (gaussianCoordinate_memLp i 2 (by simp)) (gaussianCoordinate_memLp j 2 (by simp))]
    simp [hij]

/-- Exact finite covariance for two actual coefficient sums. This is the
probabilistic edge needed by dyadic Schauder covariance calculations. -/
theorem covariance_gaussianFiniteSum (s : Finset ℕ) (a b : ℕ → ℝ) :
    cov[gaussianFiniteSum s a, gaussianFiniteSum s b; gaussianSequenceMeasure] =
      ∑ i : s, a i * b i := by
  unfold gaussianFiniteSum
  rw [covariance_fun_sum_fun_sum
    (fun i : s => (gaussianCoordinate_memLp i 2 (by simp)).const_mul (a i))
    (fun i : s => (gaussianCoordinate_memLp i 2 (by simp)).const_mul (b i))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, covariance_gaussianCoordinate]
  simp [mul_ite]

/-- The exact variance is the actual finite square sum of coefficients. -/
theorem variance_gaussianFiniteSum (s : Finset ℕ) (a : ℕ → ℝ) :
    Var[gaussianFiniteSum s a; gaussianSequenceMeasure] = ∑ i : s, (a i) ^ 2 := by
  rw [← covariance_self (measurable_gaussianFiniteSum s a).aemeasurable,
    covariance_gaussianFiniteSum]
  simp only [pow_two]

/-- Exact centered real Gaussian law for every literal finite weighted sum. -/
theorem gaussianFiniteSum_hasLaw (s : Finset ℕ) (a : ℕ → ℝ) :
    HasLaw (gaussianFiniteSum s a)
      (gaussianReal 0 (∑ i : s, (a i) ^ 2).toNNReal) gaussianSequenceMeasure := by
  refine ⟨(measurable_gaussianFiniteSum s a).aemeasurable, ?_⟩
  rw [(gaussianFiniteSum_hasGaussianLaw s a).map_eq_gaussianReal,
    integral_gaussianFiniteSum, variance_gaussianFiniteSum]

end InterlacingDiffusions.Stochastic
