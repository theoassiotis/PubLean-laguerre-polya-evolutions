module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientContinuityFamily

/-! Actual approximating diffusion coefficients evaluated at approximating
states. Uniform compact coefficient approximation and state L¹ Cauchy give
coefficient L² Cauchy; no Lipschitz constant uniform in the index is needed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis

/-- A pointwise three-square estimate for two actual approximating
coefficients. Each approximation is used only on the actual state domain. -/
lemma approximate_coefficient_sub_sq_le
    {σ f g : ℝ → ℝ} {D : Set ℝ} {a b : ℝ≥0}
    (hf : ∀ x ∈ D, |f x - σ x| ≤ (a : ℝ))
    (hg : ∀ x ∈ D, |g x - σ x| ≤ (b : ℝ))
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    (f x - g y) ^ 2 ≤ 3 * (a : ℝ) ^ 2 +
      3 * (σ x - σ y) ^ 2 + 3 * (b : ℝ) ^ 2 := by
  have ha : (f x - σ x) ^ 2 ≤ (a : ℝ) ^ 2 := by
    nlinarith [hf x hx, sq_abs (f x - σ x), abs_nonneg (f x - σ x), a.coe_nonneg]
  have hb : (σ y - g y) ^ 2 ≤ (b : ℝ) ^ 2 := by
    have h := hg y hy
    rw [abs_sub_comm] at h
    nlinarith [h, sq_abs (σ y - g y), abs_nonneg (σ y - g y), b.coe_nonneg]
  nlinarith [sq_nonneg ((f x - σ x) - (σ x - σ y)),
    sq_nonneg ((f x - σ x) - (σ y - g y)),
    sq_nonneg ((σ x - σ y) - (σ y - g y))]

/-- The actual mixed coefficient square is integrable and satisfies the
three-square expectation estimate. Its integrability is proved by the
integrable majorant, with no integrability premise repeating the conclusion. -/
theorem integral_approximate_coefficient_sub_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ f g : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ D, |σ x| ≤ M) {a b : ℝ≥0}
    (hf : ∀ x ∈ D, |f x - σ x| ≤ (a : ℝ))
    (hg : ∀ x ∈ D, |g x - σ x| ≤ (b : ℝ)) {U V : Ω → ℝ}
    (hstate : ∀ᵐ ω ∂μ, U ω ∈ D ∧ V ω ∈ D)
    (hσmeas : AEStronglyMeasurable (fun ω => σ (U ω) - σ (V ω)) μ)
    (hmeas : AEStronglyMeasurable (fun ω => f (U ω) - g (V ω)) μ) :
    Integrable (fun ω => (f (U ω) - g (V ω)) ^ 2) μ ∧
    (∫ ω, (f (U ω) - g (V ω)) ^ 2 ∂μ) ≤ 3 * (a : ℝ) ^ 2 +
      3 * (∫ ω, (σ (U ω) - σ (V ω)) ^ 2 ∂μ) + 3 * (b : ℝ) ^ 2 := by
  have hsq := integrable_coefficient_sub_sq μ hM0 hM hstate hσmeas
  have hi1 : Integrable (fun ω => 3 * (a : ℝ) ^ 2 + 3 * (σ (U ω) - σ (V ω)) ^ 2) μ :=
    (integrable_const (3 * (a : ℝ) ^ 2)).add (hsq.const_mul 3)
  have hmajor := hi1.add (integrable_const (3 * (b : ℝ) ^ 2))
  have hbound : ∀ᵐ ω ∂μ, (f (U ω) - g (V ω)) ^ 2 ≤
      3 * (a : ℝ) ^ 2 + 3 * (σ (U ω) - σ (V ω)) ^ 2 + 3 * (b : ℝ) ^ 2 := by
    filter_upwards [hstate] with ω hω
    exact approximate_coefficient_sub_sq_le hf hg hω.1 hω.2
  have hi : Integrable (fun ω => (f (U ω) - g (V ω)) ^ 2) μ := by
    apply hmajor.mono' (hmeas.pow 2)
    filter_upwards [hbound] with ω hω
    change ‖(f (U ω) - g (V ω)) ^ 2‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, 3 * (a : ℝ) ^ 2 + 3 * (σ (U ω) - σ (V ω)) ^ 2 + 3 * (b : ℝ) ^ 2 ∂μ :=
      integral_mono_ae hi hmajor hbound
    _ = _ := by
      rw [integral_add hi1 (integrable_const (3 * (b : ℝ) ^ 2)),
        integral_add (integrable_const (3 * (a : ℝ) ^ 2)) (hsq.const_mul 3), integral_const_mul]
      simp [integral_const_mul]

/-- Actual uniformly approximating coefficients evaluated at actual L¹
Cauchy states form a uniform-time L² Cauchy family. The approximation errors
are an arbitrary nonnegative schedule tending to zero. -/
theorem uniform_integral_approximate_coefficient_sub_sq_cauchy
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hσ : UniformContinuousOn σ D)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (f : ℕ → ℝ → ℝ) (ε : ℕ → ℝ≥0)
    (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0))
    (hf : ∀ n x, x ∈ D → |f n x - σ x| ≤ (ε n : ℝ))
    (X : ℕ → ι → Ω → ℝ) (S : Set ι)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D)
    (hσmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X m t ω) - σ (X n t ω)) μ)
    (hmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => f m (X m t ω) - f n (X n t ω)) μ)
    (hint : ∀ m n t, t ∈ S → Integrable (fun ω => |X m t ω - X n t ω|) μ)
    (hcauchy : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X m t ω - X n t ω| ∂μ) < r) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, (f m (X m t ω) - f n (X n t ω)) ^ 2 ∂μ) < r := by
  intro r hr
  have hesq : Tendsto (fun n => (ε n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using hε.pow 2
  obtain ⟨Nε, hNε⟩ := eventually_atTop.mp
    (hesq.eventually (gt_mem_nhds (by positivity : 0 < r / 12)))
  obtain ⟨Nσ, hNσ⟩ := uniform_integral_coefficient_sub_sq_cauchy μ hσ hM0 hM X S
    hstate hσmeas hint hcauchy (r / 6) (by positivity)
  refine ⟨max Nε Nσ, fun m hm n hn t ht => ?_⟩
  have hmε := hNε m ((le_max_left _ _).trans hm)
  have hnε := hNε n ((le_max_left _ _).trans hn)
  have hσsmall := hNσ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn) t ht
  have hest := (integral_approximate_coefficient_sub_sq_le μ hM0 hM (hf m) (hf n)
    ((hstate m t ht).and (hstate n t ht)) (hσmeas m n t ht) (hmeas m n t ht)).2
  linarith

/-- A finite measure transports uniform Cauchy estimates for nonnegative
actual integrands into Cauchy integrals. Pairwise bounds supply integrability. -/
theorem integral_nonneg_cauchy_of_uniform
    {ι : Type*} [MeasurableSpace ι] (ν : Measure ι) [IsFiniteMeasure ν]
    (Z : ℕ → ℕ → ι → ℝ) (S : Set ι) (hS : ∀ᵐ t ∂ν, t ∈ S)
    (hmeas : ∀ m n, AEStronglyMeasurable (Z m n) ν)
    (h0 : ∀ m n t, t ∈ S → 0 ≤ Z m n t)
    (hbound : ∀ m n, ∃ C : ℝ, ∀ t ∈ S, Z m n t ≤ C)
    (hcauchy : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S, Z m n t < r) :
    (∀ m n, Integrable (Z m n) ν) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (∫ t, Z m n t ∂ν) < r := by
  have hi : ∀ m n, Integrable (Z m n) ν := by
    intro m n
    obtain ⟨C, hC⟩ := hbound m n
    apply (integrable_const C).mono' (hmeas m n)
    filter_upwards [hS] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 m n t ht)] using hC t ht
  refine ⟨hi, fun r hr => ?_⟩
  have hv : 0 ≤ ν.real univ := measureReal_nonneg
  have hv1 : 0 < ν.real univ + 1 := by positivity
  let a : ℝ := r / (ν.real univ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N, hN⟩ := hcauchy a ha
  refine ⟨N, fun m hm n hn => ?_⟩
  have he : (∫ t, Z m n t ∂ν) ≤ a * ν.real univ := by
    calc
      _ ≤ ∫ _ : ι, a ∂ν := by
        apply integral_mono_ae (hi m n) (integrable_const a)
        filter_upwards [hS] with t ht
        exact (hN m hm n hn t ht).le
      _ = _ := by simp [mul_comm]
  have har : a * (ν.real univ + 1) = r := by dsimp [a]; field_simp
  have hlt : a * ν.real univ < r := by nlinarith
  exact he.trans_lt hlt

/-- Actual mixed approximation coefficient-square integrals are Cauchy on
finite time measures. A single N controls the whole time domain before
integration; outer integrability is a proved conclusion. -/
theorem integral_time_approximate_coefficient_sub_sq_cauchy
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ι) [IsFiniteMeasure ν]
    {σ : ℝ → ℝ} {D : Set ℝ} {M : ℝ} (hσ : UniformContinuousOn σ D)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ D, |σ x| ≤ M)
    (f : ℕ → ℝ → ℝ) (ε : ℕ → ℝ≥0)
    (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0))
    (hf : ∀ n x, x ∈ D → |f n x - σ x| ≤ (ε n : ℝ))
    (X : ℕ → ι → Ω → ℝ) (S : Set ι) (hS : ∀ᵐ t ∂ν, t ∈ S)
    (hstate : ∀ n t, t ∈ S → ∀ᵐ ω ∂μ, X n t ω ∈ D)
    (hσmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => σ (X m t ω) - σ (X n t ω)) μ)
    (hmeas : ∀ m n t, t ∈ S →
      AEStronglyMeasurable (fun ω => f m (X m t ω) - f n (X n t ω)) μ)
    (hint : ∀ m n t, t ∈ S → Integrable (fun ω => |X m t ω - X n t ω|) μ)
    (htime : ∀ m n, AEStronglyMeasurable
      (fun t => ∫ ω, (f m (X m t ω) - f n (X n t ω)) ^ 2 ∂μ) ν)
    (hcauchy : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ S,
      (∫ ω, |X m t ω - X n t ω| ∂μ) < r) :
    (∀ m n, Integrable (fun t => ∫ ω, (f m (X m t ω) - f n (X n t ω)) ^ 2 ∂μ) ν) ∧
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (∫ t, ∫ ω, (f m (X m t ω) - f n (X n t ω)) ^ 2 ∂μ ∂ν) < r := by
  apply integral_nonneg_cauchy_of_uniform ν
    (fun m n t => ∫ ω, (f m (X m t ω) - f n (X n t ω)) ^ 2 ∂μ) S hS htime
  · exact fun _ _ _ _ => integral_nonneg fun _ => sq_nonneg _
  · intro m n
    refine ⟨3 * (ε m : ℝ) ^ 2 + 12 * M ^ 2 + 3 * (ε n : ℝ) ^ 2, fun t ht => ?_⟩
    have hs := (hstate m t ht).and (hstate n t ht)
    have he := (integral_approximate_coefficient_sub_sq_le μ hM0 hM (hf m) (hf n)
      hs (hσmeas m n t ht) (hmeas m n t ht)).2
    have hcap := integral_coefficient_sub_sq_le_cap μ hM0 hM hs (hσmeas m n t ht)
    linarith
  · exact uniform_integral_approximate_coefficient_sub_sq_cauchy μ hσ hM0 hM f ε hε hf X S
      hstate hσmeas hmeas hint hcauchy

end InterlacingDiffusions.Analysis
