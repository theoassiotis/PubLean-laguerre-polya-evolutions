module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Bounded tests and integrable densities for a reversible subprobability
kernel. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A bounded real test remains bounded after taking its action under
a kernel of mass at most one. -/
theorem norm_integral_subprobability_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ univ ≤ 1) {f : E → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)
  refine h.trans ?_
  have hm : μ.real univ ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  simpa using mul_le_mul_of_nonneg_left hm hC

variable {E : Type*} [MeasurableSpace E]

/-- Integration against a finite measure composed with a finite kernel,
for an arbitrary bounded measurable signed function. -/
theorem integral_bind_finiteKernel_bounded {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] (κ : Kernel D E) [IsFiniteKernel κ]
    (g : E → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    (∫ y, g y ∂μ.bind κ) = ∫ x, (∫ y, g y ∂κ x) ∂μ := by
  have hInt : Integrable (g ∘ Prod.snd) (μ ⊗ₘ κ) :=
    (integrable_const C).mono' (hg.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun z => hC z.2))
  change (∫ y, g y ∂κ ∘ₘ μ) = _
  rw [← Measure.snd_compProd μ κ]
  change (∫ y, g y ∂Measure.map Prod.snd (μ ⊗ₘ κ)) = _
  rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  exact Measure.integral_compProd hInt

/-- Detailed balance can be tested with an integrable function of one
coordinate and a bounded measurable function of the other. -/
theorem reversibleKernel_integral_product (ν : Measure E) [SFinite ν]
    (κ : Kernel E E) [IsFiniteKernel κ] (hκ : ∀ x, κ x univ ≤ 1)
    (hrev : Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ)
    (f g : E → ℝ) (hf : Measurable f) (hfi : Integrable f ν)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C) :
    (∫ x, f x * (∫ y, g y ∂κ x) ∂ν) =
      ∫ y, (∫ x, f x ∂κ y) * g y ∂ν := by
  let V (z : E × E) := f z.1 * g z.2
  have hVm : Measurable V := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hV : Integrable V (ν ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff hVm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => ?_), ?_⟩
    · exact ((integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hG)).const_mul (f x)
    · refine ((hfi.norm).const_mul C).mono'
        (hVm.norm.stronglyMeasurable.integral_kernel_prod_right).aestronglyMeasurable ?_
      apply ae_of_all _
      intro x
      have hi : ∫ y, ‖g y‖ ∂κ x ≤ C := by
        have he : ‖∫ y, ‖g y‖ ∂κ x‖ ≤ C :=
          norm_integral_subprobability_le (κ x) (hκ x) hC (fun y => by simpa using hG y)
        exact le_trans (le_abs_self _) he
      have hh : 0 ≤ ∫ y, ‖V (x,y)‖ ∂κ x := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hh]
      simp only [V, norm_mul, integral_const_mul]
      exact mul_comm C ‖f x‖ ▸ mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  have hSwap : Integrable (V ∘ Prod.swap) (ν ⊗ₘ κ) := by
    apply (integrable_map_measure hVm.aestronglyMeasurable measurable_swap.aemeasurable).mp
    rw [hrev]
    exact hV
  have he : (∫ z, V z ∂ν ⊗ₘ κ) = ∫ z, V (Prod.swap z) ∂ν ⊗ₘ κ := by
    rw [← integral_map measurable_swap.aemeasurable hVm.aestronglyMeasurable, hrev]
  change (∫ z, V z ∂ν ⊗ₘ κ) = ∫ z, (V ∘ Prod.swap) z ∂ν ⊗ₘ κ at he
  rw [Measure.integral_compProd hV, Measure.integral_compProd hSwap] at he
  simpa only [V, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    integral_const_mul, integral_mul_const] using he

/-- Reversibility and subprobability give (L^1) contraction for
nonnegative integrable functions. -/
theorem reversibleKernel_nonnegative_integral_integrable (ν : Measure E) [SFinite ν]
    (κ : Kernel E E) [IsFiniteKernel κ] (hκ : ∀ x, κ x univ ≤ 1)
    (hrev : Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ)
    (g : E → ℝ) (hg : Measurable g) (hgi : Integrable g ν) (hG : ∀ y, 0 ≤ g y) :
    Integrable (fun x => ∫ y, g y ∂κ x) ν ∧
      (∫ x, (∫ y, g y ∂κ x) ∂ν) ≤ ∫ x, g x ∂ν := by
  have hA : Integrable (fun z : E × E => g z.1) (ν ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff (hg.comp measurable_fst).aestronglyMeasurable).mpr
    refine ⟨?_, hgi.norm.mono'
      ((hg.comp measurable_fst).norm.stronglyMeasurable.integral_kernel_prod_right).aestronglyMeasurable ?_⟩
    · exact ae_of_all _ (fun x => by change Integrable (fun _ => g x) (κ x); exact integrable_const _)
    apply ae_of_all _
    intro x
    exact norm_integral_subprobability_le (κ x) (hκ x) (norm_nonneg _) (fun _ => (norm_norm _).le)
  have hB : Integrable (fun z : E × E => g z.2) (ν ⊗ₘ κ) := by
    change Integrable ((fun z : E × E => g z.1) ∘ Prod.swap) (ν ⊗ₘ κ)
    apply (integrable_map_measure (hg.comp measurable_fst).aestronglyMeasurable measurable_swap.aemeasurable).mp
    rw [hrev]
    exact hA
  have hInt : Integrable (fun x => ∫ y, g y ∂κ x) ν := by
    refine ((Measure.integrable_compProd_iff hB.aestronglyMeasurable).mp hB).2.congr ?_
    exact ae_of_all _ (fun x => integral_congr_ae (ae_of_all _ (fun y => Real.norm_of_nonneg (hG y))))
  have he := reversibleKernel_integral_product ν κ hκ hrev g (fun _ => 1) hg hgi measurable_const
    1 zero_le_one (fun _ => by simp)
  simp only [mul_one] at he
  refine ⟨hInt, ?_⟩
  rw [← he]
  apply integral_mono (hgi.mul_bdd (measurable_const.stronglyMeasurable.integral_kernel).aestronglyMeasurable
    (ae_of_all _ (fun x => norm_integral_subprobability_le (κ x) (hκ x) zero_le_one (fun _ => by simp)))) hgi
  intro x
  apply mul_le_of_le_one_right (hG x)
  exact (le_abs_self _).trans
    (norm_integral_subprobability_le (κ x) (hκ x) zero_le_one (fun _ => by simp))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
