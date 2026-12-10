module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Uniformly continuous bounded coefficients carry L¹ distances of states
into L² distances of coefficients. This is an analytic prerequisite for the
compact approximation argument in arXiv:1607.07182v3 §5.1; no stochastic
solution or pathwise convergence is asserted here. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace InterlacingDiffusions.Analysis

/-- The actual compact-state cap controls coefficient differences. -/
lemma coefficient_sub_sq_le {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ D, |σ x| ≤ M) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    (σ x - σ y) ^ 2 ≤ 4 * M ^ 2 := by
  have h : |σ x - σ y| ≤ 2 * M :=
    (abs_sub (σ x) (σ y)).trans (by linarith [hM x hx, hM y hy])
  have hs := sq_le_sq₀ (abs_nonneg (σ x - σ y)) (by positivity : 0 ≤ 2 * M) |>.mpr h
  nlinarith [sq_abs (σ x - σ y)]

/-- A single δ works for every pair in the actual state domain. The far
part of the pointwise split uses the literal coefficient cap 4M². -/
theorem exists_coefficient_sub_sq_bound {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ}
    (hσ : UniformContinuousOn σ D) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ D, |σ x| ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, ∀ y ∈ D,
      (σ x - σ y) ^ 2 ≤ η ^ 2 + (4 * M ^ 2 / δ) * |x - y| := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hσ η hη
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  by_cases hxy : |x - y| < δ
  · have hc : |σ x - σ y| < η := by
      simpa only [Real.dist_eq] using hclose x hx y hy (by simpa only [Real.dist_eq] using hxy)
    have hs : (σ x - σ y) ^ 2 ≤ η ^ 2 := by
      nlinarith [sq_abs (σ x - σ y), abs_nonneg (σ x - σ y)]
    exact hs.trans (le_add_of_nonneg_right (by positivity))
  · have hfar : δ ≤ |x - y| := le_of_not_gt hxy
    have hh : 4 * M ^ 2 ≤ (4 * M ^ 2 / δ) * |x - y| := by
      calc
        4 * M ^ 2 = (4 * M ^ 2 / δ) * δ := by field_simp
        _ ≤ (4 * M ^ 2 / δ) * |x - y| := mul_le_mul_of_nonneg_left hfar (by positivity)
    exact (coefficient_sub_sq_le hM0 hM hx hy).trans (hh.trans (le_add_of_nonneg_left (sq_nonneg η)))

/-- Bounded coefficient differences have an actual integrable square.
Measurability is stated on the actual composed random variables. -/
lemma integrable_coefficient_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M) {U V : Ω → ℝ}
    (hstate : ∀ᵐ ω ∂μ, U ω ∈ D ∧ V ω ∈ D)
    (hmeas : AEStronglyMeasurable (fun ω => σ (U ω) - σ (V ω)) μ) :
    Integrable (fun ω => (σ (U ω) - σ (V ω)) ^ 2) μ := by
  apply (integrable_const (4 * M ^ 2)).mono' (hmeas.pow 2)
  filter_upwards [hstate] with ω hω
  change ‖(σ (U ω) - σ (V ω)) ^ 2‖ ≤ 4 * M ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact coefficient_sub_sq_le hM0 hM hω.1 hω.2

/-- On a common probability space, the compact-state coefficient error is
bounded by η² plus a fixed multiple of the actual state L¹ error. -/
theorem exists_integral_coefficient_sub_sq_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ}
    (hσ : UniformContinuousOn σ D) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ D, |σ x| ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U V : Ω → ℝ,
      (∀ᵐ ω ∂μ, U ω ∈ D ∧ V ω ∈ D) →
      AEStronglyMeasurable (fun ω => σ (U ω) - σ (V ω)) μ →
      Integrable (fun ω => |U ω - V ω|) μ →
      (∫ ω, (σ (U ω) - σ (V ω)) ^ 2 ∂μ) ≤
        η ^ 2 + (4 * M ^ 2 / δ) * ∫ ω, |U ω - V ω| ∂μ := by
  obtain ⟨δ, hδ, hb⟩ := exists_coefficient_sub_sq_bound hσ hM0 hM hη
  refine ⟨δ, hδ, fun U V hs hm hi => ?_⟩
  have hsq := integrable_coefficient_sub_sq μ hM0 hM hs hm
  have hmajor := (integrable_const (η ^ 2)).add (hi.const_mul (4 * M ^ 2 / δ))
  calc
    _ ≤ ∫ ω, η ^ 2 + (4 * M ^ 2 / δ) * |U ω - V ω| ∂μ := by
      apply integral_mono_ae hsq hmajor
      filter_upwards [hs] with ω hω
      exact hb (U ω) hω.1 (V ω) hω.2
    _ = _ := by rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]; simp

/-- The only continuity input needed for the expectation estimate on a
compact state domain is actual continuity on that domain. -/
theorem exists_integral_coefficient_sub_sq_bound_of_compact
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} (hD : IsCompact D) (hσ : ContinuousOn σ D)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U V : Ω → ℝ,
      (∀ᵐ ω ∂μ, U ω ∈ D ∧ V ω ∈ D) →
      AEStronglyMeasurable (fun ω => σ (U ω) - σ (V ω)) μ →
      Integrable (fun ω => |U ω - V ω|) μ →
      (∫ ω, (σ (U ω) - σ (V ω)) ^ 2 ∂μ) ≤
        η ^ 2 + (4 * M ^ 2 / δ) * ∫ ω, |U ω - V ω| ∂μ :=
  exists_integral_coefficient_sub_sq_bound μ (hD.uniformContinuousOn_of_continuous hσ) hM0 hM hη

end InterlacingDiffusions.Analysis
