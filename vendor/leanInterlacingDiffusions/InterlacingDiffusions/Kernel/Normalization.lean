module

public import Mathlib.Probability.Kernel.WithDensity

/-! Abstract normalization by an actual kernel integral.
This is the measure-theoretic prerequisite for an interlacing link, independent of
the diffusion and semigroup identifications in the source. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The actual integral of the weight against the original kernel. -/
def kernelNormalizer (κ : Kernel A B) (h : B → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  ∫⁻ b, h b ∂κ a

/-- A weighted kernel divided by its actual normalizing integral. -/
def normalizedLink (κ : Kernel A B) [IsSFiniteKernel κ] (h : B → ℝ≥0∞) : Kernel A B :=
  Kernel.withDensity κ (fun a b => h b / kernelNormalizer κ h a)

theorem measurable_kernelNormalizer (κ : Kernel A B) [IsSFiniteKernel κ]
    {h : B → ℝ≥0∞} (hh : Measurable h) : Measurable (kernelNormalizer κ h) :=
  hh.lintegral_kernel

theorem measurable_normalizedLink_density (κ : Kernel A B) [IsSFiniteKernel κ]
    {h : B → ℝ≥0∞} (hh : Measurable h) :
    Measurable (Function.uncurry (fun a b => h b / kernelNormalizer κ h a)) :=
  (hh.comp measurable_snd).div ((measurable_kernelNormalizer κ hh).comp measurable_fst)

theorem normalizedLink_apply (κ : Kernel A B) [IsSFiniteKernel κ]
    {h : B → ℝ≥0∞} (hh : Measurable h) (a : A) :
    normalizedLink κ h a = (κ a).withDensity (fun b => h b / kernelNormalizer κ h a) :=
  Kernel.withDensity_apply κ (measurable_normalizedLink_density κ hh) a

theorem normalizedLink_apply_set (κ : Kernel A B) [IsSFiniteKernel κ]
    {h : B → ℝ≥0∞} (hh : Measurable h) (a : A) (s : Set B) :
    normalizedLink κ h a s = ∫⁻ b in s, h b / kernelNormalizer κ h a ∂κ a :=
  Kernel.withDensity_apply' κ (measurable_normalizedLink_density κ hh) a s

theorem normalizedLink_univ (κ : Kernel A B) [IsSFiniteKernel κ]
    {h : B → ℝ≥0∞} (hh : Measurable h)
    (hH : ∀ a, 0 < kernelNormalizer κ h a ∧ kernelNormalizer κ h a < ⊤) (a : A) :
    normalizedLink κ h a Set.univ = 1 := by
  rw [normalizedLink_apply_set κ hh, setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hh]
  exact ENNReal.mul_inv_cancel (ne_of_gt (hH a).1) (ne_of_lt (hH a).2)

/-- Positive, finite values of the actual integral give a probability kernel. -/
theorem isMarkovKernel_normalizedLink (κ : Kernel A B) [IsSFiniteKernel κ]
    {h : B → ℝ≥0∞} (hh : Measurable h)
    (hH : ∀ a, 0 < kernelNormalizer κ h a ∧ kernelNormalizer κ h a < ⊤) :
    IsMarkovKernel (normalizedLink κ h) :=
  ⟨fun a => ⟨normalizedLink_univ κ hh hH a⟩⟩

theorem normalizedLink_absolutelyContinuous (κ : Kernel A B) [IsSFiniteKernel κ]
    (h : B → ℝ≥0∞) (a : A) : normalizedLink κ h a ≪ κ a :=
  Kernel.withDensity_absolutelyContinuous _ a

/-- Any null set of the original kernel remains null after normalization. -/
theorem normalizedLink_apply_eq_zero (κ : Kernel A B) [IsSFiniteKernel κ]
    (h : B → ℝ≥0∞) (a : A) {s : Set B} (hs : κ a s = 0) :
    normalizedLink κ h a s = 0 :=
  normalizedLink_absolutelyContinuous κ h a hs

end InterlacingDiffusions
