module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientContinuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Uniform time L¹ Cauchy estimates imply coefficient L² Cauchy estimates
on the actual common state domain. Time indices may be real or nonnegative
real; finite time measures also give the actual iterated-integral estimate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace InterlacingDiffusions.Analysis

/-- Uniform-in-time state L¹ Cauchy implies uniform-in-time coefficient
square-mean Cauchy. All processes live on the same probability space and
actually take values in the domain where the coefficient is controlled. -/
theorem uniform_integral_coefficient_sub_sq_cauchy
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hσ : UniformContinuousOn σ D)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (X : ℕ → ι → Ω → ℝ) (S : Set ι)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D)
    (hmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X m t ω) - σ (X n t ω)) μ)
    (hint : ∀ m n t, t ∈ S → Integrable (fun ω => |X m t ω - X n t ω|) μ)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X m t ω - X n t ω| ∂μ) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) < ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hb⟩ := exists_integral_coefficient_sub_sq_bound μ hσ hM0 hM
    (Real.sqrt_pos.mpr hhalf)
  let C : ℝ := 4 * M ^ 2 / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC1 : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := hcauchy (ε / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  have hstate' : ∀ᵐ ω ∂μ, X m t ω ∈ D ∧ X n t ω ∈ D :=
    (hstate m t ht).and (hstate n t ht)
  have he := hb (X m t) (X n t) hstate' (hmeas m n t ht) (hint m n t ht)
  rw [Real.sq_sqrt hhalf.le] at he
  have hi0 : 0 ≤ ∫ ω, |X m t ω - X n t ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hsmall : C * (∫ ω, |X m t ω - X n t ω| ∂μ) < ε / 2 := by
    calc
      _ ≤ (C + 1) * (∫ ω, |X m t ω - X n t ω| ∂μ) :=
        mul_le_mul_of_nonneg_right (by linarith) hi0
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left (hN m hm n hn t ht) hC1
      _ = ε / 2 := by field_simp
  change (∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) < ε
  change (∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) ≤ ε / 2 + C * _ at he
  linarith

/-- Compactness supplies the uniform-continuity input without any global
continuity assumption on the coefficient. -/
theorem uniform_integral_coefficient_sub_sq_cauchy_of_compact
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} (hD : IsCompact D) (hσ : ContinuousOn σ D)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (X : ℕ → ι → Ω → ℝ) (S : Set ι)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D)
    (hmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X m t ω) - σ (X n t ω)) μ)
    (hint : ∀ m n t, t ∈ S → Integrable (fun ω => |X m t ω - X n t ω|) μ)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X m t ω - X n t ω| ∂μ) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) < ε :=
  uniform_integral_coefficient_sub_sq_cauchy μ (hD.uniformContinuousOn_of_continuous hσ)
    hM0 hM X S hstate hmeas hint hcauchy

/-- The actual coefficient square expectation is bounded by the cap. -/
lemma integral_coefficient_sub_sq_le_cap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ D, |σ x| ≤ M) {U V : Ω → ℝ}
    (hstate : ∀ᵐ ω ∂μ, U ω ∈ D ∧ V ω ∈ D)
    (hmeas : AEStronglyMeasurable (fun ω => σ (U ω) - σ (V ω)) μ) :
    (∫ ω, (σ (U ω) - σ (V ω)) ^ 2 ∂μ) ≤ 4 * M ^ 2 := by
  calc
    _ ≤ ∫ _ : Ω, 4 * M ^ 2 ∂μ := by
      apply integral_mono_ae (integrable_coefficient_sub_sq μ hM0 hM hstate hmeas)
        (integrable_const _)
      filter_upwards [hstate] with ω hω
      exact coefficient_sub_sq_le hM0 hM hω.1 hω.2
    _ = _ := by simp

/-- Actual iterated coefficient-square integrals are Cauchy for every finite
time measure supported on S. Their integrability follows from the cap and
the stated measurability of the actual expectation, rather than being an
assumed convergence input. -/
theorem integral_time_coefficient_sub_sq_cauchy
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ι) [IsFiniteMeasure ν]
    {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hσ : UniformContinuousOn σ D)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (X : ℕ → ι → Ω → ℝ) (S : Set ι) (hS : ∀ᵐ t ∂ν, t ∈ S)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D)
    (hmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X m t ω) - σ (X n t ω)) μ)
    (hint : ∀ m n t, t ∈ S → Integrable (fun ω => |X m t ω - X n t ω|) μ)
    (htime : ∀ m n, AEStronglyMeasurable
      (fun t => ∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) ν)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X m t ω - X n t ω| ∂μ) < ε) :
    (∀ m n, Integrable (fun t => ∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) ν) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (∫ t, ∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ ∂ν) < ε := by
  have hi : ∀ m n, Integrable
      (fun t => ∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ) ν := by
    intro m n
    apply (integrable_const (4 * M ^ 2)).mono' (htime m n)
    filter_upwards [hS] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact integral_coefficient_sub_sq_le_cap μ hM0 hM
      ((hstate m t ht).and (hstate n t ht)) (hmeas m n t ht)
  refine ⟨hi, fun ε hε => ?_⟩
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  have hv1 : 0 < ν.real univ + 1 := by positivity
  let r : ℝ := ε / (ν.real univ + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨N, hN⟩ := uniform_integral_coefficient_sub_sq_cauchy μ hσ hM0 hM
    X S hstate hmeas hint hcauchy r hr
  refine ⟨N, fun m hm n hn => ?_⟩
  have he : (∫ t, ∫ ω, (σ (X m t ω) - σ (X n t ω)) ^ 2 ∂μ ∂ν) ≤ r * ν.real univ := by
    calc
      _ ≤ ∫ _ : ι, r ∂ν := by
        apply integral_mono_ae (hi m n) (integrable_const r)
        filter_upwards [hS] with t ht
        exact (hN m hm n hn t ht).le
      _ = _ := by simp [mul_comm]
  have hre : r * (ν.real univ + 1) = ε := by dsimp [r]; field_simp
  have hlt : r * ν.real univ < ε := by nlinarith
  exact he.trans_lt hlt

end InterlacingDiffusions.Analysis
