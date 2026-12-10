module

public import LaguerreEvolution.Internal.AbsoluteSignCalculus
public import LaguerreEvolution.Internal.JacobiAbsoluteCorrection
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! Sign-weighted synchronous Jacobi noise is genuinely continuous at coincidence. -/

public section

open Set Filter MeasureTheory
open scoped NNReal

namespace LaguerreGeneral.Internal

lemma jacobi_signed_noise_continuous :
    Continuous (fun z : ℝ × ℝ => Real.sign (z.1 - z.2) *
      (jacobiItoDiffusion z.1 - jacobiItoDiffusion z.2)) :=
  signed_difference_continuous jacobiItoDiffusion jacobiItoDiffusion_continuous

lemma jacobi_signed_noise_bound (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖Real.sign (x - y) * (jacobiItoDiffusion x - jacobiItoDiffusion y)‖ ≤ 2 := by
  have hd : ‖jacobiItoDiffusion x - jacobiItoDiffusion y‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [jacobiItoDiffusion_bound x hx, jacobiItoDiffusion_bound y hy])
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (show ‖Real.sign (x - y)‖ ≤ 1 by simpa only [Real.norm_eq_abs] using real_sign_abs_le_one (x - y))
    (norm_nonneg _)).trans (by simpa only [one_mul] using hd)

lemma jacobi_signed_noise_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (fun t ω => Real.sign (X t ω - Y t ω) *
      (jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω))) := by
  intro t
  exact jacobi_signed_noise_continuous.comp_stronglyMeasurable ((hX t).prodMk (hY t))

lemma jacobi_signed_noise_paths_continuous {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => Real.sign (X t ω - Y t ω) *
      (jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω))) := by
  filter_upwards [hX, hY] with ω hx hy
  exact jacobi_signed_noise_continuous.comp (hx.prodMk hy)

end LaguerreGeneral.Internal
