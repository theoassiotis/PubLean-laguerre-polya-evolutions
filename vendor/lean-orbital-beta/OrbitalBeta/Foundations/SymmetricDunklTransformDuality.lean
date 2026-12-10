module

public import OrbitalBeta.Foundations.DunklImaginaryDuality
public import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini duality for the actual constructed positive-imaginary-axis kernel.
This concerns its precise displayed integral convention. No orbital identity,
transform inversion, or identification with another Fourier convention is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem continuous_joint_symmetricDunklImaginaryTest (κ : ℝ) (hκ : 0 ≤ κ) :
    Continuous (fun q : (σ → ℝ) × (σ → ℝ) => symmetricDunklImaginaryTest κ hκ q.2 q.1) := by
  have hterm (e : Equiv.Perm σ) : Continuous
      (fun q : (σ → ℝ) × (σ → ℝ) =>
        dunklTaylorSum κ hκ (q.1 ∘ e) (imaginaryCoordinates q.2)) := by
    have hp : Continuous (fun q : (σ → ℝ) × (σ → ℝ) =>
        (q.1 ∘ e,imaginaryCoordinates q.2)) :=
      (continuous_pi (fun i => (continuous_apply (e i)).comp continuous_fst)).prodMk
        (continuous_imaginaryCoordinates.comp continuous_snd)
    exact Continuous.comp
      (g := fun q : (σ → ℝ) × (σ → ℂ) => dunklTaylorSum κ hκ q.1 q.2)
      (f := fun q : (σ → ℝ) × (σ → ℝ) => (q.1 ∘ e,imaginaryCoordinates q.2))
      (continuous_joint_dunklTaylorSum κ hκ) hp
  have hs : Continuous (fun q : (σ → ℝ) × (σ → ℝ) =>
      ∑ e : Equiv.Perm σ, dunklTaylorSum κ hκ (q.1 ∘ e) (imaginaryCoordinates q.2)) :=
    continuous_finsetSum _ (fun e _ => hterm e)
  exact (continuous_const : Continuous (fun _ : (σ → ℝ) × (σ → ℝ) =>
    (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹)).mul hs

/-- Weighted product integrability follows from the actual norm-one bound. -/
theorem integrable_symmetricDunklImaginaryTest_weighted_prod (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : Measure (σ → ℝ)) [IsFiniteMeasure μ] [SFinite ν]
    {f : (σ → ℝ) → ℂ} (hf : Integrable f ν) :
    Integrable (fun q : (σ → ℝ) × (σ → ℝ) =>
      f q.2*symmetricDunklImaginaryTest κ hκ q.2 q.1) (μ.prod ν) := by
  exact (hf.comp_snd μ).mul_bdd
    (continuous_joint_symmetricDunklImaginaryTest κ hκ).aestronglyMeasurable
    (ae_of_all _ (fun q => norm_symmetricDunklTaylorSum_imaginary_le_one κ hκ q.1 q.2))

/-- Duality for finite spectral measures and arbitrary integrable complex tests,
with the actual same positive-I convention on both sides. -/
theorem integral_symmetricDunklTransform_mul (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : Measure (σ → ℝ)) [IsFiniteMeasure μ] [SFinite ν]
    {f : (σ → ℝ) → ℂ} (hf : Integrable f ν) :
    (∫ x, f x*symmetricDunklTransform κ hκ μ x ∂ν) =
      ∫ a, ∫ x, f x*symmetricDunklImaginaryTest κ hκ a x ∂ν ∂μ := by
  have hswap := integral_integral_swap (μ := μ) (ν := ν)
    (f := fun a x => f x*symmetricDunklImaginaryTest κ hκ x a)
    (integrable_symmetricDunklImaginaryTest_weighted_prod κ hκ μ ν hf)
  have hleft : (∫ x, f x*symmetricDunklTransform κ hκ μ x ∂ν) =
      ∫ x, ∫ a, f x*symmetricDunklImaginaryTest κ hκ x a ∂μ ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change f x*(∫ a, symmetricDunklImaginaryTest κ hκ x a ∂μ) =
        ∫ a, f x*symmetricDunklImaginaryTest κ hκ x a ∂μ
      rw [integral_const_mul])
  rw [hleft, ← hswap]
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => congrArg (fun c : ℂ => f x*c)
      (symmetricDunklImaginaryTest_swap κ hκ x a)))

end OrbitalBeta.Foundations
