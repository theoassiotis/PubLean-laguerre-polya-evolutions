module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientLimitApproximation

/-! Actual Lipschitz drift limits from supplied state square-mean limits.
The timed adapter states the per-index energy bounds needed for all-index
time integrability; compact actual state domains supply them. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis

/-- Only actual L² membership of the state difference is required. Individual
state moments are not needed for this Lipschitz drift difference estimate. -/
theorem integral_lipschitz_sub_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b : ℝ → ℝ)
    (L : ℝ≥0) (hb : LipschitzWith L b) {U V : Ω → ℝ}
    (h2 : MemLp (fun ω => U ω - V ω) 2 μ)
    (hmeas : AEStronglyMeasurable (fun ω => b (U ω) - b (V ω)) μ) :
    MemLp (fun ω => b (U ω) - b (V ω)) 2 μ ∧
    (∫ ω, (b (U ω) - b (V ω)) ^ 2 ∂μ) ≤
      (L : ℝ) ^ 2 * ∫ ω, (U ω - V ω) ^ 2 ∂μ := by
  have hbound (ω : Ω) : ‖b (U ω) - b (V ω)‖ ≤ (L : ℝ) * ‖U ω - V ω‖ :=
    hb.norm_sub_le _ _
  have hout : MemLp (fun ω => b (U ω) - b (V ω)) 2 μ := by
    apply (h2.const_mul (L : ℝ)).of_le hmeas
    exact Eventually.of_forall fun ω => by
      simpa only [norm_mul, Real.norm_of_nonneg L.coe_nonneg] using hbound ω
  refine ⟨hout, ?_⟩
  calc
    _ ≤ ∫ ω, (L : ℝ) ^ 2 * (U ω - V ω) ^ 2 ∂μ := by
      apply integral_mono hout.integrable_sq (h2.integrable_sq.const_mul _)
      intro ω
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hbound ω) 2
      simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using hs
    _ = _ := integral_const_mul _ _

/-- Uniform-time state square-mean convergence gives uniform-time actual
Lipschitz drift square-mean convergence. -/
theorem uniform_integral_lipschitz_sub_sq_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : ℝ → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι)
    (h2 : ∀ n t, t ∈ S → MemLp (fun ω => X n t ω - Z t ω) 2 μ)
    (hmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => b (X n t ω) - b (Z t ω)) μ)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) < r) :
    (∀ n t, t ∈ S → MemLp (fun ω => b (X n t ω) - b (Z t ω)) 2 μ) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (b (X n t ω) - b (Z t ω)) ^ 2 ∂μ) < r := by
  have he := fun n t ht => integral_lipschitz_sub_sq_le μ b L hb (h2 n t ht) (hmeas n t ht)
  refine ⟨fun n t ht => (he n t ht).1, fun r hr => ?_⟩
  have hL0 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have hL1 : 0 < (L : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨N, hN⟩ := hconv (r / ((L : ℝ) ^ 2 + 1)) (by positivity)
  refine ⟨N, fun n hn t ht => ?_⟩
  have hstate0 : 0 ≤ ∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ (L : ℝ) ^ 2 * ∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ := (he n t ht).2
    _ ≤ ((L : ℝ) ^ 2 + 1) * ∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right (by linarith) hstate0
    _ < ((L : ℝ) ^ 2 + 1) * (r / ((L : ℝ) ^ 2 + 1)) :=
      mul_lt_mul_of_pos_left (hN n hn t ht) hL1
    _ = r := by field_simp

/-- Compact actual state membership supplies a common finite state energy
cap, including early sequence indices. This discharges the explicit energy
bound in the finite-time drift limit adapter. -/
theorem exists_uniform_integral_sub_sq_bound_of_compact
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Set ℝ} (hD : IsCompact D) (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D ∧ Z t ω ∈ D)
    (h2 : ∀ n t, t ∈ S → MemLp (fun ω => X n t ω - Z t ω) 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t ∈ S → (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) ≤ C := by
  obtain ⟨R, hR⟩ := hD.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (id : ℝ → ℝ) D)
  let B : ℝ := max R 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ D, |id x| ≤ B := by
    intro x hx
    have hxnorm : |x| ≤ R := by simpa only [id_eq, Real.norm_eq_abs] using hR x hx
    exact hxnorm.trans (le_max_left _ _)
  refine ⟨4 * B ^ 2, by positivity, fun n t ht => ?_⟩
  exact integral_coefficient_sub_sq_le_cap μ hB0 hB (hstate n t ht) (h2 n t ht).aestronglyMeasurable

/-- Actual time-integrated drift errors converge to zero on every finite
time measure. The stated per-index state energy caps and actual expected
drift-square measurability prove time integrability. -/
theorem integral_time_lipschitz_sub_sq_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) (ν : Measure ι) [IsFiniteMeasure ν]
    (b : ℝ → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (X : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ) (S : Set ι) (hS : ∀ᵐ t ∂ν, t ∈ S)
    (h2 : ∀ n t, t ∈ S → MemLp (fun ω => X n t ω - Z t ω) 2 μ)
    (hmeas : ∀ n t, t ∈ S →
      AEStronglyMeasurable (fun ω => b (X n t ω) - b (Z t ω)) μ)
    (hbound : ∀ n, ∃ C : ℝ, ∀ t ∈ S, (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) ≤ C)
    (htime : ∀ n, AEStronglyMeasurable
      (fun t => ∫ ω, (b (X n t ω) - b (Z t ω)) ^ 2 ∂μ) ν)
    (hconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (X n t ω - Z t ω) ^ 2 ∂μ) < r) :
    (∀ n, Integrable (fun t => ∫ ω, (b (X n t ω) - b (Z t ω)) ^ 2 ∂μ) ν) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N,
      (∫ t, ∫ ω, (b (X n t ω) - b (Z t ω)) ^ 2 ∂μ ∂ν) < r := by
  apply integral_nonneg_tendsto_of_uniform ν
    (fun n t => ∫ ω, (b (X n t ω) - b (Z t ω)) ^ 2 ∂μ) S hS htime
  · exact fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
  · intro n
    obtain ⟨C, hC⟩ := hbound n
    refine ⟨(L : ℝ) ^ 2 * C, fun t ht => ?_⟩
    exact (integral_lipschitz_sub_sq_le μ b L hb (h2 n t ht) (hmeas n t ht)).2 |>.trans
      (mul_le_mul_of_nonneg_left (hC t ht) (sq_nonneg _))
  · exact (uniform_integral_lipschitz_sub_sq_tendsto μ b L hb X Z S h2 hmeas hconv).2

end InterlacingDiffusions.Analysis
