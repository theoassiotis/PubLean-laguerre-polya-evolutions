module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity

/-! Kernels given by actual densities and their composition by Tonelli. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- The kernel with density `f a` against the actual measure `μ`. -/
def densityKernel (μ : Measure B) [SFinite μ] (f : A → B → ℝ≥0∞) : Kernel A B :=
  Kernel.withDensity (Kernel.const A μ) f

theorem densityKernel_apply (μ : Measure B) [SFinite μ] {f : A → B → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (a : A) :
    densityKernel μ f a = μ.withDensity (f a) :=
  Kernel.withDensity_apply (Kernel.const A μ) hf a

theorem densityKernel_apply_set (μ : Measure B) [SFinite μ] {f : A → B → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (a : A) (s : Set B) :
    densityKernel μ f a s = ∫⁻ b in s, f a b ∂μ :=
  Kernel.withDensity_apply' (Kernel.const A μ) hf a s

theorem lintegral_densityKernel (μ : Measure B) [SFinite μ] {f : A → B → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (a : A) {h : B → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ b, h b ∂densityKernel μ f a = ∫⁻ b, f a b * h b ∂μ :=
  Kernel.lintegral_withDensity (Kernel.const A μ) hf a hh

theorem densityKernel_isSFinite (μ : Measure B) [SFinite μ] (f : A → B → ℝ≥0∞)
    (hfin : ∀ a b, f a b ≠ ∞) : IsSFiniteKernel (densityKernel μ f) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const A μ) hfin

/-- Joint measurability of the actual convolution density. -/
theorem measurable_density_convolution (μ : Measure B) [SFinite μ]
    {f : A → B → ℝ≥0∞} {g : B → C → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (fun a c => ∫⁻ b, f a b * g b c ∂μ)) := by
  have hm : Measurable (fun p : (A × C) × B => f p.1.1 p.2 * g p.2 p.1.2) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.lintegral_prod_right

/-- Composition of actual density kernels is integration over the actual
intermediate measure. The proof is Tonelli, not an assumed kernel identity. -/
theorem densityKernel_comp (μ : Measure B) (ν : Measure C) [SFinite μ] [SFinite ν]
    {f : A → B → ℝ≥0∞} {g : B → C → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    densityKernel ν g ∘ₖ densityKernel μ f =
      densityKernel ν (fun a c => ∫⁻ b, f a b * g b c ∂μ) := by
  apply Kernel.ext_fun
  intro a h hh
  rw [Kernel.lintegral_comp _ _ _ hh,
    lintegral_densityKernel _ hf _ hh.lintegral_kernel,
    lintegral_densityKernel _ (measurable_density_convolution μ hf hg) _ hh]
  calc
    ∫⁻ b, f a b * ∫⁻ c, h c ∂densityKernel ν g b ∂μ =
        ∫⁻ b, ∫⁻ c, f a b * (g b c * h c) ∂ν ∂μ := by
      apply lintegral_congr
      intro b
      rw [lintegral_densityKernel _ hg _ hh]
      exact (lintegral_const_mul (f a b)
        (show Measurable (fun c => g b c * h c) from (hg.of_uncurry_left).mul hh)).symm
    _ = ∫⁻ c, ∫⁻ b, f a b * (g b c * h c) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      exact ((hf.of_uncurry_left.comp measurable_fst).mul
        (hg.mul (hh.comp measurable_snd))).aemeasurable
    _ = ∫⁻ c, (∫⁻ b, f a b * g b c ∂μ) * h c ∂ν := by
      apply lintegral_congr
      intro c
      simp_rw [← mul_assoc]
      exact lintegral_mul_const _
        (hf.of_uncurry_left.mul (hg.of_uncurry_right))

end InterlacingDiffusions
