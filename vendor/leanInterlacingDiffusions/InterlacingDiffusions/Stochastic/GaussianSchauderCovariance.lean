module

public import InterlacingDiffusions.Stochastic.GaussianSchauderApproximations

/-! Exact finite covariance of the actual Schauder approximations and
covariance convergence of the constructed Gaussian series. Identification of
the deterministic tent kernel with min(s,t) on [0,1] is kept separate. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

/-- The actual finite coefficient labels: one linear coefficient and every
hat coefficient in the first N levels. -/
abbrev SchauderFiniteIndex (N : ℕ) := Unit ⊕ Σ m : Finset.range N, Fin (2 ^ (m : ℕ))

def schauderFiniteIndexCoordinate (N : ℕ) : SchauderFiniteIndex N → ℕ
  | .inl _ => 0
  | .inr ⟨m, k⟩ => dyadicGaussianIndex m k

def schauderFiniteIndexCoefficient (N : ℕ) (t : ℝ) : SchauderFiniteIndex N → ℝ
  | .inl _ => t
  | .inr ⟨m, k⟩ => schauderAmplitude m * schauderHat ((2 : ℝ) ^ (m : ℕ) * t - k)

/-- Dyadic coefficient blocks really are disjoint; no independence of reused
coordinates is assumed in the finite covariance calculation. -/
theorem schauderFiniteIndexCoordinate_injective (N : ℕ) :
    Function.Injective (schauderFiniteIndexCoordinate N) := by
  intro i j hij
  cases i with
  | inl u =>
    cases j with
    | inl v => rfl
    | inr mk =>
      obtain ⟨m, k⟩ := mk
      have hp : 0 < (2 : ℕ) ^ (m : ℕ) := by positivity
      simp only [schauderFiniteIndexCoordinate, dyadicGaussianIndex] at hij
      omega
  | inr mk =>
    obtain ⟨m, k⟩ := mk
    cases j with
    | inl u =>
      have hp : 0 < (2 : ℕ) ^ (m : ℕ) := by positivity
      simp only [schauderFiniteIndexCoordinate, dyadicGaussianIndex] at hij
      omega
    | inr nl =>
      obtain ⟨n, l⟩ := nl
      simp only [schauderFiniteIndexCoordinate] at hij
      have hmn : (m : ℕ) = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsmall := dyadicGaussianIndex_lt hlt k
          have hlarge : 2 ^ (n : ℕ) ≤ dyadicGaussianIndex n l := Nat.le_add_right _ _
          omega
        · have hsmall := dyadicGaussianIndex_lt hlt l
          have hlarge : 2 ^ (m : ℕ) ≤ dyadicGaussianIndex m k := Nat.le_add_right _ _
          omega
      have hmn' : m = n := Subtype.ext hmn
      subst n
      have hkl : k = l := Fin.ext (Nat.add_left_cancel hij)
      subst l
      rfl

/-- Literal finite weighted-coordinate presentation of the actual partial. -/
def schauderFiniteCombination (N : ℕ) (t : ℝ) (ω : GaussianSequenceSample) : ℝ :=
  ∑ i : SchauderFiniteIndex N, schauderFiniteIndexCoefficient N t i *
    gaussianCoordinate (schauderFiniteIndexCoordinate N i) ω

theorem gaussianSchauderPartial_eq_combination (N : ℕ) (t : ℝ) (ω : GaussianSequenceSample) :
    gaussianSchauderPartial N t ω = schauderFiniteCombination N t ω := by
  rw [gaussianSchauderPartialFunctional_apply]
  simp [gaussianSchauderPartialFunctional, schauderFiniteCombination, SchauderFiniteIndex,
    schauderFiniteIndexCoefficient, schauderFiniteIndexCoordinate, Fintype.sum_sum_type,
    Fintype.sum_sigma, Finset.restrict_def, Finset.mul_sum, mul_comm, mul_left_comm]

/-- General finite covariance for actual distinct coordinates of the Gaussian
supply, used with the proved dyadic index injection. -/
theorem covariance_gaussianFiniteCombination {ι : Type*} [Fintype ι]
    (κ : ι → ℕ) (hκ : Function.Injective κ) (a b : ι → ℝ) :
    cov[fun ω => ∑ i, a i * gaussianCoordinate (κ i) ω,
      fun ω => ∑ i, b i * gaussianCoordinate (κ i) ω; gaussianSequenceMeasure] =
      ∑ i, a i * b i := by
  rw [covariance_fun_sum_fun_sum
    (fun i => (gaussianCoordinate_memLp (κ i) 2 (by simp)).const_mul (a i))
    (fun i => (gaussianCoordinate_memLp (κ i) 2 (by simp)).const_mul (b i))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, covariance_gaussianCoordinate]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hneq : κ i ≠ κ j := fun h => hji (hκ h).symm
    simp [hneq]
  · simp

/-- The deterministic covariance kernel of the actual first N Schauder levels.
No min(s,t) identity is built into this definition. -/
def schauderCovariancePartial (N : ℕ) (s t : ℝ) : ℝ :=
  s * t + ∑ m ∈ Finset.range N, schauderAmplitude m ^ 2 *
    ∑ k : Fin (2 ^ m), schauderHat ((2 : ℝ) ^ m * s - k) * schauderHat ((2 : ℝ) ^ m * t - k)

/-- Exact covariance of the actual finite approximations is proved from the
actual distinct independent Gaussian coefficients. -/
theorem covariance_gaussianSchauderPartial (N : ℕ) (s t : ℝ) :
    cov[gaussianSchauderPartial N s, gaussianSchauderPartial N t; gaussianSequenceMeasure] =
      schauderCovariancePartial N s t := by
  have heq (r : ℝ) : gaussianSchauderPartial N r = schauderFiniteCombination N r :=
    funext (gaussianSchauderPartial_eq_combination N r)
  rw [heq s, heq t]
  unfold schauderFiniteCombination
  rw [covariance_gaussianFiniteCombination _ (schauderFiniteIndexCoordinate_injective N)]
  simp only [SchauderFiniteIndex, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_sigma, schauderFiniteIndexCoefficient]
  unfold schauderCovariancePartial
  rw [← Finset.sum_coe_sort (Finset.range N) (fun m => schauderAmplitude m ^ 2 *
    ∑ k : Fin (2 ^ m), schauderHat ((2 : ℝ) ^ m * s - k) * schauderHat ((2 : ℝ) ^ m * t - k))]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Variance convergence is derived for actual centered Gaussian probability
limits. No uniform-integrability or moment-convergence premise is assumed. -/
theorem variance_tendsto_of_centered_gaussian_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (v : ℕ → ℝ≥0) (hLaw : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P)
    (hconv : TendstoInMeasure P X atTop Y) :
    Tendsto (fun n => Var[X n; P]) atTop (𝓝 Var[Y; P]) := by
  obtain ⟨v₀, hY, hv⟩ := centered_gaussian_limit_parameter P X Y v hLaw hconv
  have hXvar (n) : Var[X n; P] = (v n : ℝ) := by
    rw [(hLaw n).variance_eq, variance_id_gaussianReal]
  have hYvar : Var[Y; P] = (v₀ : ℝ) := by rw [hY.variance_eq, variance_id_gaussianReal]
  simpa only [hXvar, hYvar, Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp hv

theorem gaussianSchauderPartial_hasLaw (N : ℕ) (t : ℝ) :
    HasLaw (gaussianSchauderPartial N t)
      (gaussianReal 0 (Var[gaussianSchauderPartial N t; gaussianSequenceMeasure]).toNNReal)
      gaussianSequenceMeasure := by
  have hG := gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_eval (N, t)
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, integral_gaussianSchauderPartial]

/-- Actual variances of the literal approximations converge to the variance of
the constructed continuous Gaussian series. -/
theorem gaussianSchauderPartial_variance_tendsto (t : ℝ) :
    Tendsto (fun N => Var[gaussianSchauderPartial N t; gaussianSequenceMeasure]) atTop
      (𝓝 Var[gaussianSchauderSeries t; gaussianSequenceMeasure]) :=
  variance_tendsto_of_centered_gaussian_limit gaussianSequenceMeasure _ _ _
    (fun N => gaussianSchauderPartial_hasLaw N t) (gaussianSchauderPartial_tendstoInMeasure t)

/-- The exact deterministic finite tent kernels converge to the covariance of
the actual constructed series. The remaining min(s,t) obligation is therefore
a purely deterministic kernel limit, rather than an unproved probabilistic
moment interchange. -/
theorem schauderCovariancePartial_tendsto (s t : ℝ) :
    Tendsto (fun N => schauderCovariancePartial N s t) atTop
      (𝓝 cov[gaussianSchauderSeries s, gaussianSchauderSeries t; gaussianSequenceMeasure]) := by
  have hG (N) : HasGaussianLaw
      (fun ω => gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω)
      gaussianSequenceMeasure :=
    gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_fun_add
      (s := (N, s)) (t := (N, t))
  have hmean (N) : (∫ ω, gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω
      ∂gaussianSequenceMeasure) = 0 := by
    rw [integral_add
      (gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_eval (N, s)).integrable
      (gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_eval (N, t)).integrable,
      integral_gaussianSchauderPartial, integral_gaussianSchauderPartial, add_zero]
  have hLaw (N) : HasLaw (fun ω => gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω)
      (gaussianReal 0 (Var[fun ω => gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω;
        gaussianSequenceMeasure]).toNNReal) gaussianSequenceMeasure := by
    refine ⟨(hG N).aemeasurable, ?_⟩
    rw [(hG N).map_eq_gaussianReal, hmean]
  have hconv : TendstoInMeasure gaussianSequenceMeasure
      (fun N ω => gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω) atTop
      (fun ω => gaussianSchauderSeries s ω + gaussianSchauderSeries t ω) := by
    exact tendstoInMeasure_of_tendsto_ae (fun N => (hG N).aemeasurable.aestronglyMeasurable)
      (gaussianSchauderPartial_tendsto_all.mono fun ω hω => (hω s).add (hω t))
  have hsum := variance_tendsto_of_centered_gaussian_limit gaussianSequenceMeasure _ _ _ hLaw hconv
  have hs := gaussianSchauderPartial_variance_tendsto s
  have ht := gaussianSchauderPartial_variance_tendsto t
  have heq (N) : cov[gaussianSchauderPartial N s, gaussianSchauderPartial N t; gaussianSequenceMeasure] =
      (Var[fun ω => gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω; gaussianSequenceMeasure] -
        Var[gaussianSchauderPartial N s; gaussianSequenceMeasure] -
        Var[gaussianSchauderPartial N t; gaussianSequenceMeasure]) / 2 := by
    have h := variance_add
      (gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_eval (N, s)).memLp_two
      (gaussianSchauderApproximation_isGaussianProcess.hasGaussianLaw_eval (N, t)).memLp_two
    change Var[fun ω => gaussianSchauderPartial N s ω + gaussianSchauderPartial N t ω; gaussianSequenceMeasure] =
      Var[gaussianSchauderPartial N s; gaussianSequenceMeasure] +
        2 * cov[gaussianSchauderPartial N s, gaussianSchauderPartial N t; gaussianSequenceMeasure] +
        Var[gaussianSchauderPartial N t; gaussianSequenceMeasure] at h
    linarith
  have heq' : cov[gaussianSchauderSeries s, gaussianSchauderSeries t; gaussianSequenceMeasure] =
      (Var[fun ω => gaussianSchauderSeries s ω + gaussianSchauderSeries t ω; gaussianSequenceMeasure] -
        Var[gaussianSchauderSeries s; gaussianSequenceMeasure] -
        Var[gaussianSchauderSeries t; gaussianSequenceMeasure]) / 2 := by
    have h := variance_add (gaussianSchauderSeries_memLp s 2 (by simp))
      (gaussianSchauderSeries_memLp t 2 (by simp))
    change Var[fun ω => gaussianSchauderSeries s ω + gaussianSchauderSeries t ω; gaussianSequenceMeasure] =
      Var[gaussianSchauderSeries s; gaussianSequenceMeasure] +
        2 * cov[gaussianSchauderSeries s, gaussianSchauderSeries t; gaussianSequenceMeasure] +
        Var[gaussianSchauderSeries t; gaussianSequenceMeasure] at h
    linarith
  have hcov := ((hsum.sub hs).sub ht).div_const 2
  simpa only [← heq, ← heq', covariance_gaussianSchauderPartial] using hcov

end InterlacingDiffusions.Stochastic
