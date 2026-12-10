module

public import InterlacingDiffusions.Stochastic.GaussianLimitLaw
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Centered Gaussian laws are closed under actual convergence in probability.
A variance-limit hypothesis is not required: it is recovered from the norm of
one nonzero characteristic-function evaluation near the origin. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic

/-- A probability limit of centered Gaussians is centered Gaussian. The
convergent variance parameter is derived from the actual limit law, rather
than assumed as an additional approximation premise. -/
theorem centered_gaussian_limit_parameter {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (v : ℕ → ℝ≥0) (hLaw : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P)
    (hconv : TendstoInMeasure P X atTop Y) :
    ∃ v₀ : ℝ≥0, HasLaw Y (gaussianReal 0 v₀) P ∧ Tendsto v atTop (𝓝 v₀) := by
  have hdist := hconv.tendstoInDistribution (fun n => (hLaw n).aemeasurable)
  have hnear : Tendsto (fun n : ℕ => ‖charFun (P.map Y) (1 / ((n : ℝ) + 1))‖)
      atTop (𝓝 1) := by
    have h := (continuous_charFun (μ := P.map Y)).norm.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Function.comp_def, charFun_zero, Measure.real, measure_univ,
      ENNReal.toReal_one, Complex.ofReal_one, norm_one] using h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnear (1 / 2) (by norm_num)
  let t : ℝ := 1 / ((N : ℝ) + 1)
  let L : ℝ := ‖charFun (P.map Y) t‖
  have hL : 0 < L := by
    have h := hN N le_rfl
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).1
    dsimp only [L, t]
    linarith
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hformula (n : ℕ) : ‖charFun (P.map (X n)) t‖ =
      Real.exp (-(v n : ℝ) * t ^ 2 / 2) := by
    rw [(hLaw n).map_eq]
    simp [charFun_gaussianReal, Complex.norm_exp, ← Complex.ofReal_pow]
    ring
  have hexp : Tendsto (fun n => Real.exp (-(v n : ℝ) * t ^ 2 / 2)) atTop (𝓝 L) := by
    simpa only [hformula] using (hdist.tendsto_charFun t).norm
  have hlog : Tendsto (fun n => -(v n : ℝ) * t ^ 2 / 2) atTop (𝓝 (Real.log L)) := by
    have h := (Real.continuousAt_log (ne_of_gt hL)).tendsto.comp hexp
    simpa only [Function.comp_def, Real.log_exp] using h
  let r : ℝ := Real.log L * (-2 / t ^ 2)
  have hreal : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 r) := by
    have h := hlog.mul_const (-2 / t ^ 2)
    have heq (n : ℕ) : (-(v n : ℝ) * t ^ 2 / 2) * (-2 / t ^ 2) = (v n : ℝ) := by
      field_simp
    simpa only [heq] using h
  have hv : Tendsto v atTop (𝓝 r.toNNReal) := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using continuous_real_toNNReal.continuousAt.tendsto.comp hreal
  exact ⟨r.toNNReal, hasLaw_gaussianReal_of_tendstoInMeasure P X Y (fun _ => 0) v
    0 r.toNNReal hLaw hconv tendsto_const_nhds hv, hv⟩

/-- Centered Gaussian closure as a law-only consumer of the derived actual
variance-parameter convergence. -/
theorem centered_gaussian_limit_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (v : ℕ → ℝ≥0) (hLaw : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P)
    (hconv : TendstoInMeasure P X atTop Y) :
    ∃ v₀ : ℝ≥0, HasLaw Y (gaussianReal 0 v₀) P := by
  obtain ⟨v₀, hY, _⟩ := centered_gaussian_limit_parameter P X Y v hLaw hconv
  exact ⟨v₀, hY⟩

end InterlacingDiffusions.Stochastic
