module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity

/-! Abstract algebra of kernel weights. These identities do not construct
diffusion kernels or establish their eigenrelations or Markov property. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- Weight a kernel by the ratio of terminal and initial functions and a scalar.
Measurability is supplied in the accompanying theorems, as for `Kernel.withDensity`. -/
def weightedKernel (κ : Kernel A B) [IsSFiniteKernel κ] (r : ℝ≥0∞)
    (hA : A → ℝ≥0∞) (hB : B → ℝ≥0∞) : Kernel A B :=
  κ.withDensity (fun a b => r * hB b / hA a)

theorem measurable_weight {hA : A → ℝ≥0∞} {hB : B → ℝ≥0∞}
    (hA_meas : Measurable hA) (hB_meas : Measurable hB) (r : ℝ≥0∞) :
    Measurable (Function.uncurry (fun a b => r * hB b / hA a)) :=
  (measurable_const.mul (hB_meas.comp measurable_snd)).div
    (hA_meas.comp measurable_fst)

/-- Finite weights preserve s-finiteness. This is deliberately separate from
the algebraic composition theorem. -/
theorem weightedKernel_isSFinite (κ : Kernel A B) [IsSFiniteKernel κ]
    (r : ℝ≥0∞) (hA : A → ℝ≥0∞) (hB : B → ℝ≥0∞)
    (hr : r ≠ ∞) (hA_zero : ∀ a, hA a ≠ 0) (hB_top : ∀ b, hB b ≠ ∞) :
    IsSFiniteKernel (weightedKernel κ r hA hB) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro a b
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top hr (hB_top b)) (hA_zero a)

theorem lintegral_weightedKernel (κ : Kernel A B) [IsSFiniteKernel κ]
    (r : ℝ≥0∞) {hA : A → ℝ≥0∞} {hB : B → ℝ≥0∞}
    (hA_meas : Measurable hA) (hB_meas : Measurable hB)
    (a : A) {f : B → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b ∂weightedKernel κ r hA hB a =
      ∫⁻ b, (r * hB b / hA a) * f b ∂κ a :=
  Kernel.lintegral_withDensity κ (measurable_weight hA_meas hB_meas r) a hf

/-- Total mass of the weighted kernel, before imposing an eigenrelation. -/
theorem weightedKernel_apply_univ (κ : Kernel A B) [IsSFiniteKernel κ]
    (r : ℝ≥0∞) {hA : A → ℝ≥0∞} {hB : B → ℝ≥0∞}
    (hA_meas : Measurable hA) (hB_meas : Measurable hB) (a : A) :
    weightedKernel κ r hA hB a Set.univ =
      (r * ∫⁻ b, hB b ∂κ a) / hA a := by
  change Kernel.withDensity κ _ a Set.univ = _
  rw [Kernel.withDensity_apply' _ (measurable_weight hA_meas hB_meas r)]
  simp only [Measure.restrict_univ, div_eq_mul_inv]
  rw [lintegral_mul_const _ (show Measurable (fun b => r * hB b) by fun_prop),
    lintegral_const_mul r hB_meas]

/-- The mass relation is an explicit sufficient condition for the weighted
kernel to be Markov. No such relation is asserted for any diffusion here. -/
theorem weightedKernel_isMarkov (κ : Kernel A B) [IsSFiniteKernel κ]
    (r : ℝ≥0∞) {hA : A → ℝ≥0∞} {hB : B → ℝ≥0∞}
    (hA_meas : Measurable hA) (hB_meas : Measurable hB)
    (hA_zero : ∀ a, hA a ≠ 0) (hA_top : ∀ a, hA a ≠ ∞)
    (hmass : ∀ a, r * ∫⁻ b, hB b ∂κ a = hA a) :
    IsMarkovKernel (weightedKernel κ r hA hB) := by
  constructor
  intro a
  constructor
  rw [weightedKernel_apply_univ _ _ hA_meas hB_meas, hmass a,
    ENNReal.div_self (hA_zero a) (hA_top a)]

/-- Intermediate weights cancel in kernel composition, provided they are
strictly positive and finite. No Markov or eigenfunction assumption is used. -/
theorem weightedKernel_comp (κ : Kernel A B) (η : Kernel B C)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (r s : ℝ≥0∞)
    {hA : A → ℝ≥0∞} {hB : B → ℝ≥0∞} {hC : C → ℝ≥0∞}
    (hA_meas : Measurable hA) (hB_meas : Measurable hB) (hC_meas : Measurable hC)
    (hB_zero : ∀ b, hB b ≠ 0) (hB_top : ∀ b, hB b ≠ ∞) :
    weightedKernel (η ∘ₖ κ) (s * r) hA hC =
      weightedKernel η s hB hC ∘ₖ weightedKernel κ r hA hB := by
  apply Kernel.ext_fun
  intro a f hf
  have hfscaled : Measurable (fun c => (s * r * hC c / hA a) * f c) := by fun_prop
  rw [lintegral_weightedKernel _ _ hA_meas hC_meas _ hf,
    Kernel.lintegral_comp _ _ _ hf,
    lintegral_weightedKernel _ _ hA_meas hB_meas _ hf.lintegral_kernel,
    Kernel.lintegral_comp _ _ _ hfscaled]
  apply lintegral_congr
  intro b
  have hfinner : Measurable (fun c => (s * hC c / hB b) * f c) := by fun_prop
  rw [lintegral_weightedKernel _ _ hB_meas hC_meas _ hf,
    ← lintegral_const_mul _ hfinner]
  apply lintegral_congr
  intro c
  simp only [div_eq_mul_inv]
  calc
    s * r * hC c * (hA a)⁻¹ * f c =
        (r * hB b * (hA a)⁻¹) * (s * hC c * (hB b)⁻¹ * f c) := by
      rw [show (r * hB b * (hA a)⁻¹) * (s * hC c * (hB b)⁻¹ * f c) =
        (s * r * hC c * (hA a)⁻¹ * f c) * (hB b * (hB b)⁻¹) by ac_rfl]
      rw [ENNReal.mul_inv_cancel (hB_zero b) (hB_top b), mul_one]

/-- An unnormalized intertwining is preserved by compatible kernel weights.
The original kernel identity remains an explicit premise. Establishing the
Markov property of the weighted kernels requires their separate mass relations. -/
theorem weightedKernel_intertwining
    (P : Kernel A A) (Q : Kernel B B) (Λ : Kernel A B)
    [IsSFiniteKernel P] [IsSFiniteKernel Q] [IsSFiniteKernel Λ]
    (r : ℝ≥0∞) {hX : A → ℝ≥0∞} {hY : B → ℝ≥0∞}
    (hX_meas : Measurable hX) (hY_meas : Measurable hY)
    (hX_zero : ∀ x, hX x ≠ 0) (hX_top : ∀ x, hX x ≠ ∞)
    (hY_zero : ∀ y, hY y ≠ 0) (hY_top : ∀ y, hY y ≠ ∞)
    (hintertwine : Λ ∘ₖ P = Q ∘ₖ Λ) :
    weightedKernel Λ 1 hX hY ∘ₖ weightedKernel P r hX hX =
      weightedKernel Q r hY hY ∘ₖ weightedKernel Λ 1 hX hY := by
  rw [← weightedKernel_comp P Λ r 1 hX_meas hX_meas hY_meas hX_zero hX_top,
    ← weightedKernel_comp Λ Q 1 r hX_meas hY_meas hY_meas hY_zero hY_top,
    one_mul, mul_one]
  congr 1

end InterlacingDiffusions
