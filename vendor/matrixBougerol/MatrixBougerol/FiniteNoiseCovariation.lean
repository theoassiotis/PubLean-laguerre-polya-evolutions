module

public import LaguerreEvolution.Internal.BrownianCrossVariation









@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.FiniteNoiseCovariation

/-- Literal weighted covariance error, with Kronecker-delta time compensator. -/
noncomputable def weightedCovariationError {ι Ω : Type*} [DecidableEq ι]
    (R : ι → ℝ≥0 → Ω → ℝ) (i j : ι) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, ξ k ω *
    ((R i (t (k + 1)) ω - R i (t k) ω) *
      (R j (t (k + 1)) ω - R j (t k) ω) -
        if i = j then (t (k + 1) : ℝ) - t k else 0)

lemma weightedCovariationError_diag {ι Ω : Type*} [DecidableEq ι]
    (R : ι → ℝ≥0 → Ω → ℝ) (i : ι) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (N : ℕ) :
    weightedCovariationError R i i t ξ N = weightedCenteredQuadraticSum (R i) t ξ N := by
  funext ω
  simp [weightedCovariationError, weightedCenteredQuadraticSum,
    centeredBrownianSquare, pow_two]

lemma weightedCovariationError_offDiag {ι Ω : Type*} [DecidableEq ι]
    (R : ι → ℝ≥0 → Ω → ℝ) (i j : ι) (hij : i ≠ j) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (N : ℕ) :
    weightedCovariationError R i j t ξ N = weightedBrownianCrossSum (R i) (R j) t ξ N := by
  funext ω
  simp only [weightedCovariationError, weightedBrownianCrossSum, crossBrownianIncrement,
    ite_eq_right hij, sub_zero]

variable {ι Ω : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {R : ι → ℝ≥0 → Ω → ℝ}
  (hR : ∀ i, IsPreBrownianReal (R i) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hRa : ∀ i, StronglyAdapted ℱ (R i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => R i t ω - R i s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => R i t ω - R i s ω) (fun ω => R j t ω - R j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap
      (fun ω => (R i t ω - R i s ω, R j t ω - R j s ω)) inferInstance) (ℱ s) P)

include hR hind hcross hjoint in
lemma weightedCovariationError_memLp_two (i j : ι) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ k, StronglyMeasurable[ℱ (t k)] (ξ k))
    (hξ2 : ∀ k, MemLp (ξ k) 2 P) (N : ℕ) :
    MemLp (weightedCovariationError R i j t ξ N) 2 P := by
  by_cases hij : i = j
  · subst j
    rw [weightedCovariationError_diag]
    exact weightedCenteredQuadraticSum_memLp_two (hR i) ℱ (hind i) t ht ξ hξ hξ2 N
  · rw [weightedCovariationError_offDiag R i j hij]
    exact weightedBrownianCrossSum_memLp_two (hR i) (hR j) ℱ
      (hcross i j hij) (hjoint i j hij) t ht ξ hξ hξ2 N

include hR hRa hind hcross hjoint in
/-- One estimate covers both the diagonal (factor 2) and mixed (factor 1) cases. -/
lemma uniform_weighted_covariation_error_energy_le (i j : ι) (T : ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ k, StronglyMeasurable[ℱ (uniformItoTime T n k)] (ξ k))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ k, ∀ᵐ ω ∂P, ‖ξ k ω‖ ≤ A) :
    (∫ ω, weightedCovariationError R i j (uniformItoTime T n) ξ (n + 1) ω ^ 2 ∂P) ≤
      2 * A ^ 2 * (T : ℝ) ^ 2 / (n + 1) := by
  by_cases hij : i = j
  · subst j
    rw [weightedCovariationError_diag]
    exact brownian_uniform_weighted_quadratic_error_le (hR i) ℱ (hRa i) (hind i)
      T n ξ hξ A hA hξA
  · rw [weightedCovariationError_offDiag R i j hij]
    have h := brownian_uniform_weighted_cross_error_le (hR i) (hR j) ℱ
      (hRa i) (hRa j) (hcross i j hij) (hjoint i j hij) T n ξ hξ A hA hξA
    calc
      _ ≤ A ^ 2 * (T : ℝ) ^ 2 / (n + 1) := h
      _ ≤ _ := by
        have hnonneg : 0 ≤ A ^ 2 * (T : ℝ) ^ 2 / ((n : ℝ) + 1) := by positivity
        calc
          _ ≤ 2 * (A ^ 2 * (T : ℝ) ^ 2 / ((n : ℝ) + 1)) := by linarith
          _ = _ := by ring

include hR hRa hind hcross hjoint in
/-- Conditional convergence for uniformly bounded predictable weights. -/
lemma uniform_weighted_covariation_error_mean_square_tendsto (i j : ι) (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n k, StronglyMeasurable[ℱ (uniformItoTime T n k)] (ξ n k))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n k, ∀ᵐ ω ∂P, ‖ξ n k ω‖ ≤ A) :
    Tendsto (fun n => ∫ ω,
      weightedCovariationError R i j (uniformItoTime T n) (ξ n) (n + 1) ω ^ 2 ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => uniform_weighted_covariation_error_energy_le hR ℱ hRa hind hcross hjoint
      i j T n (ξ n) (hξ n) A hA (hξA n))
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

include hR hRa hind hcross hjoint in
/-- The same covariance errors converge to zero in measure, entry by entry. -/
lemma uniform_weighted_covariation_error_tendstoInMeasure (i j : ι) (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n k, StronglyMeasurable[ℱ (uniformItoTime T n k)] (ξ n k))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n k, ∀ᵐ ω ∂P, ‖ξ n k ω‖ ≤ A) :
    TendstoInMeasure P
      (fun n => weightedCovariationError R i j (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  apply real_tendstoInMeasure_of_mean_square_tendsto
  · intro n
    simpa only [sub_zero] using weightedCovariationError_memLp_two hR ℱ hind hcross hjoint
      i j (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (hξ n)
      (fun k => MemLp.of_bound (((hξ n k).mono (ℱ.le _)).aestronglyMeasurable)
        A (hξA n k)) (n + 1)
  · simpa only [sub_zero] using
      uniform_weighted_covariation_error_mean_square_tendsto hR ℱ hRa hind hcross hjoint
        i j T ξ hξ A hA hξA

end MatrixBougerol.FiniteNoiseCovariation
