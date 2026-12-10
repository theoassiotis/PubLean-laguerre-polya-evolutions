module

public import LaguerreEvolution.Internal.L2Indicator
import Mathlib.Tactic

/-! Actual multiplication by an essentially bounded scalar function on real L². -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace LaguerreGeneral.Internal

lemma bounded_mul_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ξ : α → ℝ) (hm : AEStronglyMeasurable ξ μ) (C : ℝ≥0)
    (hb : ∀ᵐ a ∂μ, ‖ξ a‖ ≤ (C : ℝ)) {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun a => ξ a * f a) 2 μ := by
  apply hf.of_le_mul (c := (C : ℝ)) (f := fun a => ξ a * f a)
    (hm.mul hf.aestronglyMeasurable)
  filter_upwards [hb] with a ha
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg (f a))

set_option backward.isDefEq.respectTransparency false in
noncomputable def realL2BoundedMultiplier {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ξ : α → ℝ) (hm : AEStronglyMeasurable ξ μ) (C : ℝ≥0)
    (hb : ∀ᵐ a ∂μ, ‖ξ a‖ ≤ (C : ℝ)) : (α →₂[μ] ℝ) →L[ℝ] (α →₂[μ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).toLp (fun a => ξ a * f a)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp_two ξ hm C hb (Lp.memLp (f + g))).coeFn_toLp,
          (bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).coeFn_toLp,
          (bounded_mul_memLp_two ξ hm C hb (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add
            ((bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).toLp (fun a => ξ a * f a))
            ((bounded_mul_memLp_two ξ hm C hb (Lp.memLp g)).toLp (fun a => ξ a * g a))]
            with a hfg hf hg hadd hout
        simp only [Pi.add_apply] at hadd hout
        rw [hfg, hout, hf, hg, hadd, mul_add]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp_two ξ hm C hb (Lp.memLp (c • f))).coeFn_toLp,
          (bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c
            ((bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).toLp (fun a => ξ a * f a))]
            with a hcf hf hsmul hout
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul hout
        rw [hcf, hout, hf, hsmul]
        ring }
    C (by
      intro f
      change ‖(bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).toLp
        (fun a => ξ a * f a)‖ ≤ (C : ℝ) * ‖f‖
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).coeFn_toLp, hb]
        with a ha hbound
      rw [ha, norm_mul]
      exact mul_le_mul_of_nonneg_right hbound (norm_nonneg (f a)))

lemma realL2BoundedMultiplier_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ξ : α → ℝ) (hm : AEStronglyMeasurable ξ μ) (C : ℝ≥0)
    (hb : ∀ᵐ a ∂μ, ‖ξ a‖ ≤ (C : ℝ)) (f : α →₂[μ] ℝ) :
    (realL2BoundedMultiplier ξ hm C hb f : α → ℝ) =ᵐ[μ] fun a => ξ a * f a :=
  (bounded_mul_memLp_two ξ hm C hb (Lp.memLp f)).coeFn_toLp

lemma realL2BoundedMultiplier_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ξ : α → ℝ) (hm : AEStronglyMeasurable ξ μ) (C : ℝ≥0)
    (hb : ∀ᵐ a ∂μ, ‖ξ a‖ ≤ (C : ℝ)) (f : α →₂[μ] ℝ) :
    ‖realL2BoundedMultiplier ξ hm C hb f‖ ≤ (C : ℝ) * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [realL2BoundedMultiplier_coeFn ξ hm C hb f, hb] with a ha hbound
  rw [ha, norm_mul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg (f a))

end LaguerreGeneral.Internal
