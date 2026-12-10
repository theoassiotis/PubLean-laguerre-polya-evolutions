module

public import LaguerreEvolution.Internal.MeanSquareIntegralBounds
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-! Genuine coupled coefficient mean-square control, with the full finite
coordinate sum and no independence assumption between input coordinates. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma finite_pi_norm_sq_le_sum_sq (n : ℕ) (v : Fin n → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (v j)) (Finset.mem_univ i))
  simpa only [Real.sq_sqrt hs] using pow_le_pow_left₀ (norm_nonneg _) hn 2

set_option backward.isDefEq.respectTransparency false in
lemma lipschitz_vector_input_mean_square_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (u v : Ω → Fin n → ℝ)
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hv : ∀ i, MemLp (fun ω => v ω i) 2 P) :
    MemLp (fun ω => f (u ω) - f (v ω)) 2 P ∧
      (∫ ω, (f (u ω) - f (v ω)) ^ 2 ∂P) ≤
        (L : ℝ) ^ 2 * ∑ i, ∫ ω, (u ω i - v ω i) ^ 2 ∂P := by
  have huV : MemLp u 2 P := MemLp.of_eval hu
  have hvV : MemLp v 2 P := MemLp.of_eval hv
  have hm := (hf.continuous.comp_aestronglyMeasurable huV.aestronglyMeasurable).sub
    (hf.continuous.comp_aestronglyMeasurable hvV.aestronglyMeasurable)
  have hb (ω) : ‖f (u ω) - f (v ω)‖ ≤ (L : ℝ) * ‖u ω - v ω‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul (u ω) (v ω)
  have h2 : MemLp (fun ω => f (u ω) - f (v ω)) 2 P := by
    apply ((huV.sub hvV).norm.const_mul (L : ℝ)).of_le hm
    exact Eventually.of_forall fun ω => by
      simpa only [norm_mul, Real.norm_of_nonneg L.coe_nonneg, Pi.sub_apply, norm_norm] using hb ω
  have hi (i) : Integrable (fun ω => (u ω i - v ω i) ^ 2) P := ((hu i).sub (hv i)).integrable_sq
  refine ⟨h2, ?_⟩
  calc
    _ ≤ ∫ ω, (L : ℝ) ^ 2 * ∑ i, (u ω i - v ω i) ^ 2 ∂P := by
      apply integral_mono h2.integrable_sq ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
      intro ω
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2
      simp only [mul_pow, Real.norm_eq_abs, sq_abs] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (finite_pi_norm_sq_le_sum_sq n (u ω - v ω)) (sq_nonneg _))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]

end LaguerreGeneral.Internal
