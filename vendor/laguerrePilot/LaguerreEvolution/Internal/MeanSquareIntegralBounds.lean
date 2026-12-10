module

public import LaguerreEvolution.Internal.BoundedPicardSequence
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! Finite-measure time-integral and Lipschitz mean-square bounds. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma sq_integral_le_realMeasure_mul_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have hi : Integrable f μ := hf.integrable (by norm_num)
  have hq (c : ℝ) : 0 ≤ μ.real univ * c ^ 2 + (-2 * ∫ x, f x ∂μ) * c + ∫ x, f x ^ 2 ∂μ := by
    have hn := integral_nonneg (μ := μ) (fun x => sq_nonneg (f x - c))
    have he : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
      funext x
      ring
    rw [he] at hn
    change 0 ≤ ∫ x, ((fun y => f y ^ 2) - (fun y => 2 * c * f y)) x + c ^ 2 ∂μ at hn
    rw [integral_add (hf.integrable_sq.sub (hi.const_mul (2 * c))) (integrable_const _),
      integral_sub' hf.integrable_sq (hi.const_mul (2 * c)), integral_const_mul, integral_const,
      smul_eq_mul] at hn
    nlinarith only [hn]
  have hd := discrim_le_zero (a := μ.real univ) (b := -2 * ∫ x, f x ∂μ)
    (c := ∫ x, f x ^ 2 ∂μ) (fun c => by simpa only [pow_two] using hq c)
  unfold discrim at hd
  nlinarith only [hd]

set_option backward.isDefEq.respectTransparency false in
lemma lipschitz_mean_square_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (u v : Ω → ℝ) (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun ω => f (u ω) - f (v ω)) 2 P ∧
      (∫ ω, (f (u ω) - f (v ω)) ^ 2 ∂P) ≤ (L : ℝ) ^ 2 * ∫ ω, (u ω - v ω) ^ 2 ∂P := by
  have hm := (hf.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
    (hf.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  have hb (ω) : ‖f (u ω) - f (v ω)‖ ≤ (L : ℝ) * ‖u ω - v ω‖ := by
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hf.dist_le_mul (u ω) (v ω)
  have h2 : MemLp (fun ω => f (u ω) - f (v ω)) 2 P := by
    apply ((hu.sub hv).const_mul (L : ℝ)).of_le hm
    exact Eventually.of_forall fun ω => by
      simpa only [norm_mul, Real.norm_of_nonneg L.coe_nonneg, Pi.sub_apply] using hb ω
  refine ⟨h2, ?_⟩
  calc
    _ ≤ ∫ ω, (L : ℝ) ^ 2 * (u ω - v ω) ^ 2 ∂P := by
      apply integral_mono h2.integrable_sq ((hu.sub hv).integrable_sq.const_mul _)
      intro ω
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2
      simpa only [mul_pow, Real.norm_eq_abs, sq_abs, Pi.sub_apply] using hs
    _ = _ := integral_const_mul _ _

end LaguerreGeneral.Internal
