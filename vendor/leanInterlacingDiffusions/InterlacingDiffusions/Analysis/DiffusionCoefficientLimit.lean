module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientContinuityApproximation
public import LaguerreEvolution.Internal.MeanSquareIntegralBounds

/-! Actual coefficient limits along a supplied sequence of states. These
analytic adapters require the actual state convergence and do not construct
or identify a stochastic solution. Upstream mean-square integral comparison
is pinned to Laguerre06453050c32e60be58ee5d6ead3703757fae423d. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis

/-- Uniform-time actual square-mean convergence implies uniform-time actual
absolute-mean convergence on a common probability space. Actual L² membership
is explicit, so a nonintegrable Bochner integral cannot satisfy the premise. -/
theorem uniform_integral_abs_tendsto_of_sq
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι)
    (h2 : ∀ n t, t ∈ S → MemLp (fun ω => X n t ω - Z t ω) 2 μ)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) < r) :
    (∀ n t, t ∈ S → Integrable (fun ω => |X n t ω - Z t ω|) μ) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X n t ω - Z t ω| ∂μ) < r := by
  refine ⟨fun n t ht => ?_, fun r hr => ?_⟩
  · simpa only [Real.norm_eq_abs] using (h2 n t ht).integrable (by norm_num) |>.norm
  · obtain ⟨N, hN⟩ := hconv (r ^ 2) (by positivity)
    refine ⟨N, fun n hn t ht => ?_⟩
    have hs := LaguerreGeneral.Internal.sq_integral_le_realMeasure_mul_integral_sq μ
      (fun ω => |X n t ω - Z t ω|) ((h2 n t ht).norm)
    simp only [sq_abs, probReal_univ, one_mul] at hs
    have he := hN n hn t ht
    have hi : 0 ≤ ∫ ω, |X n t ω - Z t ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
    nlinarith

/-- A bounded uniformly continuous coefficient carries actual uniform-time
L¹ convergence to actual uniform-time coefficient square-mean convergence. -/
theorem uniform_integral_coefficient_sub_sq_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hσ : UniformContinuousOn σ D)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D ∧ Z t ω ∈ D)
    (hmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X n t ω) - σ (Z t ω)) μ)
    (hint : ∀ n t, t ∈ S → Integrable (fun ω => |X n t ω - Z t ω|) μ)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X n t ω - Z t ω| ∂μ) < r) :
    (∀ n t, t ∈ S → Integrable (fun ω => (σ (X n t ω) - σ (Z t ω)) ^ 2) μ) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (σ (X n t ω) - σ (Z t ω)) ^ 2 ∂μ) < r := by
  refine ⟨fun n t ht => integrable_coefficient_sub_sq μ hM0 hM (hstate n t ht) (hmeas n t ht),
    fun r hr => ?_⟩
  have hhalf : 0 < r / 2 := by positivity
  obtain ⟨δ, hδ, hb⟩ := exists_integral_coefficient_sub_sq_bound μ hσ hM0 hM
    (Real.sqrt_pos.mpr hhalf)
  let C : ℝ := 4 * M ^ 2 / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC1 : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := hconv (r / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun n hn t ht => ?_⟩
  have he := hb (X n t) (Z t) (hstate n t ht) (hmeas n t ht) (hint n t ht)
  rw [Real.sq_sqrt hhalf.le] at he
  have hi0 : 0 ≤ ∫ ω, |X n t ω - Z t ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hsmall : C * (∫ ω, |X n t ω - Z t ω| ∂μ) < r / 2 := by
    calc
      _ ≤ (C + 1) * (∫ ω, |X n t ω - Z t ω| ∂μ) :=
        mul_le_mul_of_nonneg_right (by linarith) hi0
      _ < (C + 1) * (r / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left (hN n hn t ht) hC1
      _ = r / 2 := by field_simp
  change (∫ ω, (σ (X n t ω) - σ (Z t ω)) ^ 2 ∂μ) ≤ r / 2 + C * _ at he
  linarith

/-- A finite time measure transports actual uniform convergence of
nonnegative expectations to convergence of their actual integrals. The
per-index bounds are used to prove outer integrability. -/
theorem integral_nonneg_tendsto_of_uniform
    {ι : Type*} [MeasurableSpace ι] (ν : Measure ι) [IsFiniteMeasure ν]
    (A : ℕ → ι → ℝ) (S : Set ι) (hS : ∀ᵐ t ∂ν, t ∈ S)
    (hmeas : ∀ n, AEStronglyMeasurable (A n) ν)
    (h0 : ∀ n t, t ∈ S → 0 ≤ A n t)
    (hbound : ∀ n, ∃ C : ℝ, ∀ t ∈ S, A n t ≤ C)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S, A n t < r) :
    (∀ n, Integrable (A n) ν) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, (∫ t, A n t ∂ν) < r := by
  have hi : ∀ n, Integrable (A n) ν := by
    intro n
    obtain ⟨C, hC⟩ := hbound n
    apply (integrable_const C).mono' (hmeas n)
    filter_upwards [hS] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 n t ht)] using hC t ht
  refine ⟨hi, fun r hr => ?_⟩
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  have hv1 : 0 < ν.real univ + 1 := by positivity
  let a : ℝ := r / (ν.real univ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N, hN⟩ := hconv a ha
  refine ⟨N, fun n hn => ?_⟩
  have he : (∫ t, A n t ∂ν) ≤ a * ν.real univ := by
    calc
      _ ≤ ∫ _ : ι, a ∂ν := by
        apply integral_mono_ae (hi n) (integrable_const a)
        filter_upwards [hS] with t ht
        exact (hN n hn t ht).le
      _ = _ := by simp [mul_comm]
  have har : a * (ν.real univ + 1) = r := by dsimp [a]; field_simp
  have hlt : a * ν.real univ < r := by nlinarith
  exact he.trans_lt hlt

end InterlacingDiffusions.Analysis
