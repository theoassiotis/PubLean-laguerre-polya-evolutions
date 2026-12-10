module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientLimit

/-! Actual mixed coefficient limits on compact state domains, including
finite-time iterated integrals. No global extension of σ is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis

/-- Uniform-time state square-mean convergence and uniform compact
coefficient approximation imply actual mixed coefficient square-mean
convergence to the coefficient of the supplied limit state. -/
theorem uniform_integral_approximate_coefficient_sub_sq_tendsto_of_compact
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} (hD : IsCompact D) (hσ : ContinuousOn σ D)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (f : ℕ → ℝ → ℝ) (ε : ℕ → ℝ≥0)
    (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0))
    (hf : ∀ n x, x ∈ D → |f n x - σ x| ≤ (ε n : ℝ))
    (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D ∧ Z t ω ∈ D)
    (hσmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X n t ω) - σ (Z t ω)) μ)
    (hmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => f n (X n t ω) - σ (Z t ω)) μ)
    (h2 : ∀ n t, t ∈ S → MemLp (fun ω => X n t ω - Z t ω) 2 μ)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) < r) :
    (∀ n t, t ∈ S → Integrable (fun ω => (f n (X n t ω) - σ (Z t ω)) ^ 2) μ) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (f n (X n t ω) - σ (Z t ω)) ^ 2 ∂μ) < r := by
  have hzero : ∀ x ∈ D, |σ x - σ x| ≤ ((0 : ℝ≥0) : ℝ) := by simp
  have hi := fun n t ht => integral_approximate_coefficient_sub_sq_le μ hM0 hM
    (hf n) hzero (hstate n t ht) (hσmeas n t ht) (hmeas n t ht)
  refine ⟨fun n t ht => (hi n t ht).1, fun r hr => ?_⟩
  obtain ⟨hL1, hL1conv⟩ := uniform_integral_abs_tendsto_of_sq μ X Z S h2 hconv
  have hsource := (uniform_integral_coefficient_sub_sq_tendsto μ
    (hD.uniformContinuousOn_of_continuous hσ) hM0 hM X Z S hstate hσmeas hL1 hL1conv).2
  have hesq : Tendsto (fun n => (ε n : ℝ) ^ 2) atTop (𝓝 0) := by simpa using hε.pow 2
  obtain ⟨Nε, hNε⟩ := eventually_atTop.mp
    (hesq.eventually (gt_mem_nhds (by positivity : 0 < r / 6)))
  obtain ⟨Nσ, hNσ⟩ := hsource (r / 6) (by positivity)
  refine ⟨max Nε Nσ, fun n hn t ht => ?_⟩
  have he := (hi n t ht).2
  simp only [NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
  have hsmallε := hNε n ((le_max_left _ _).trans hn)
  have hsmallσ := hNσ n ((le_max_right _ _).trans hn) t ht
  linarith

/-- Finite-time integrals of the actual mixed approximation errors converge
to zero. Time integrability is proved from the actual compact cap and
per-index approximation error; only actual outer measurability is assumed. -/
theorem integral_time_approximate_coefficient_sub_sq_tendsto_of_compact
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ι) [IsFiniteMeasure ν]
    {σ : ℝ → ℝ} {D : Set ℝ} (hD : IsCompact D) (hσ : ContinuousOn σ D)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (f : ℕ → ℝ → ℝ) (ε : ℕ → ℝ≥0)
    (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0))
    (hf : ∀ n x, x ∈ D → |f n x - σ x| ≤ (ε n : ℝ))
    (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι) (hS : ∀ᵐ t ∂ν, t ∈ S)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D ∧ Z t ω ∈ D)
    (hσmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X n t ω) - σ (Z t ω)) μ)
    (hmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => f n (X n t ω) - σ (Z t ω)) μ)
    (h2 : ∀ n t, t ∈ S → MemLp (fun ω => X n t ω - Z t ω) 2 μ)
    (htime : ∀ n, AEStronglyMeasurable
      (fun t => ∫ ω, (f n (X n t ω) - σ (Z t ω)) ^ 2 ∂μ) ν)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) < r) :
    (∀ n, Integrable (fun t => ∫ ω, (f n (X n t ω) - σ (Z t ω)) ^ 2 ∂μ) ν) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N,
      (∫ t, ∫ ω, (f n (X n t ω) - σ (Z t ω)) ^ 2 ∂μ ∂ν) < r := by
  apply integral_nonneg_tendsto_of_uniform ν
    (fun n t => ∫ ω, (f n (X n t ω) - σ (Z t ω)) ^ 2 ∂μ) S hS htime
  · exact fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
  · intro n
    refine ⟨3 * (ε n : ℝ) ^ 2 + 12 * M ^ 2, fun t ht => ?_⟩
    have hzero : ∀ x ∈ D, |σ x - σ x| ≤ ((0 : ℝ≥0) : ℝ) := by simp
    have he := (integral_approximate_coefficient_sub_sq_le μ hM0 hM (hf n) hzero
      (hstate n t ht) (hσmeas n t ht) (hmeas n t ht)).2
    simp only [NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
    have hcap := integral_coefficient_sub_sq_le_cap μ hM0 hM (hstate n t ht) (hσmeas n t ht)
    linarith
  · exact (uniform_integral_approximate_coefficient_sub_sq_tendsto_of_compact μ hD hσ
      hM0 hM f ε hε hf X Z S hstate hσmeas hmeas h2 hconv).2

end InterlacingDiffusions.Analysis
