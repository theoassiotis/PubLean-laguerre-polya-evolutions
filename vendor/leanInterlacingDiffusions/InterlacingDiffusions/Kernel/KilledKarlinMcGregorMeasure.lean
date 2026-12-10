module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorDensity
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Identification of a finite positive law from actual signed-density test
integrals. Positivity of the candidate density is proved from the test identity,
rather than required in order to apply positive-measure extensionality. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace InterlacingDiffusions

/-- Nonnegativity follows from bounded measurable test identities with an
actual positive measure, provided the signed density is genuinely integrable. -/
theorem ae_nonneg_of_bounded_test_integrals {E : Type*} [MeasurableSpace E]
    (ν M : Measure E) (k : E → ℝ) (hk : Integrable k M)
    (htest : ∀ F : E → ℝ, Measurable F →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖F y‖ ≤ B) →
      (∫ y, F y ∂ν) = ∫ y, k y * F y ∂M) :
    0 ≤ᵐ[M] k := by
  apply ae_nonneg_of_forall_setIntegral_nonneg hk
  intro s hs _
  have h := htest (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs)
    ⟨1, zero_le_one, fun y => by by_cases hy : y ∈ s <;> simp [hy]⟩
  have hmul : (fun y => k y * s.indicator (fun _ => (1 : ℝ)) y) = s.indicator k := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy]
  rw [hmul] at h
  simp_rw [integral_indicator hs] at h
  rw [← h]
  apply integral_nonneg
  intro y
  by_cases hy : y ∈ s <;> simp

/-- A signed integrable candidate density with the same bounded measurable
integrals as a finite law is that law. The candidate's nonnegativity is a
consequence, and is not an extensionality premise. -/
theorem measure_eq_withDensity_of_bounded_test_integrals {E : Type*}
    [MeasurableSpace E] (ν M : Measure E) [IsFiniteMeasure ν]
    (k : E → ℝ) (hk : Integrable k M)
    (htest : ∀ F : E → ℝ, Measurable F →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖F y‖ ≤ B) →
      (∫ y, F y ∂ν) = ∫ y, k y * F y ∂M) :
    ν = M.withDensity (fun y => ENNReal.ofReal (k y)) := by
  have hnonneg := ae_nonneg_of_bounded_test_integrals ν M k hk htest
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hk.integrableOn (ae_restrict_of_ae hnonneg)]
  have h := htest (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs)
    ⟨1, zero_le_one, fun y => by by_cases hy : y ∈ s <;> simp [hy]⟩
  have hmul : (fun y => k y * s.indicator (fun _ => (1 : ℝ)) y) = s.indicator k := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy]
  rw [hmul, integral_indicator hs, integral_indicator hs] at h
  rw [← h, integral_const]
  simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν s)]

end InterlacingDiffusions
