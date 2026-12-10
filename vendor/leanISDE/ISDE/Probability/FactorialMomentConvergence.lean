import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-! Uniform square bounds allow passage to the limit in expectations of
nonnegative factorial statistics under a common coupling. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ISDE

private theorem le_min_add_inv_mul_square (x R : ℝ≥0∞) (hR : R ≠ 0) (hR' : R ≠ ∞) :
    x ≤ min x R + R⁻¹ * x^2 := by
  rcases le_total x R with h | h
  · rw [min_eq_left h]
    exact le_self_add
  · calc
      x = R⁻¹ * R * x := by rw [ENNReal.inv_mul_cancel hR hR', one_mul]
      _ ≤ R⁻¹ * x ^ 2 := by rw [pow_two, ← mul_assoc]; gcongr
      _ ≤ min x R + R⁻¹ * x ^ 2 := le_add_self

/-- A nonnegative sequence converging almost surely with uniformly bounded
second moments has convergent expectations. -/
theorem tendsto_lintegral_of_ae_tendsto_of_square_bound {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {F : ℕ → A → ℝ≥0∞} {G : A → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n))
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (G a)))
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hbound : ∀ n, (∫⁻ a, F n a ^ 2 ∂μ) ≤ B) :
    Tendsto (fun n => ∫⁻ a, F n a ∂μ) atTop (𝓝 (∫⁻ a, G a ∂μ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact (lintegral_mono_ae (hlim.mono fun _ h => h.liminf_eq.ge)).trans
      (lintegral_liminf_le hF)
  · have hR (R : ℝ≥0∞) (hR₀ : R ≠ 0) (hR' : R ≠ ∞) :
        limsup (fun n => ∫⁻ a, F n a ∂μ) atTop ≤
          (∫⁻ a, G a ∂μ) + R⁻¹ * B := by
      have hclipped : Tendsto (fun n => ∫⁻ a, min (F n a) R ∂μ) atTop
          (𝓝 (∫⁻ a, min (G a) R ∂μ)) := by
        apply tendsto_lintegral_of_dominated_convergence (fun _ => R)
          (fun n => (hF n).min measurable_const)
        · exact fun _ => ae_of_all _ fun _ => min_le_right _ _
        · rw [lintegral_const]
          exact ENNReal.mul_ne_top hR' (measure_ne_top _ _)
        · exact hlim.mono fun _ hh => hh.min tendsto_const_nhds
      calc
        _ ≤ limsup (fun n => (∫⁻ a, min (F n a) R ∂μ) + R⁻¹ * B) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
          calc
            _ ≤ ∫⁻ a, min (F n a) R + R⁻¹ * F n a ^ 2 ∂μ :=
              lintegral_mono fun a => le_min_add_inv_mul_square _ R hR₀ hR'
            _ = (∫⁻ a, min (F n a) R ∂μ) + R⁻¹ * (∫⁻ a, F n a ^ 2 ∂μ) := by
              rw [lintegral_add_left ((hF n).min measurable_const),
                lintegral_const_mul _ ((hF n).pow_const _)]
            _ ≤ _ := by gcongr; exact hbound n
        _ = (∫⁻ a, min (G a) R ∂μ) + R⁻¹ * B :=
          (hclipped.add tendsto_const_nhds).limsup_eq
        _ ≤ _ := by
          gcongr with a
          exact min_le_left _ _
    let R (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((m : ℝ) + 1)
    have hRpos (m : ℕ) : 0 < (m : ℝ) + 1 := by positivity
    have htail : Tendsto (fun m => (R m)⁻¹ * B) atTop (𝓝 0) := by
      have hEq (m : ℕ) : (R m)⁻¹ * B = ENNReal.ofReal (B.toReal * (1 / ((m : ℝ) + 1))) := by
        dsimp only [R]
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB,
          one_div, ENNReal.ofReal_inv_of_pos (hRpos m), mul_comm]
      simp_rw [hEq]
      simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto (B.toReal * 0)).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B.toReal)
    have hsum := tendsto_const_nhds (x := ∫⁻ a, G a ∂μ) |>.add htail
    rw [add_zero] at hsum
    exact ge_of_tendsto' hsum fun m =>
      hR (R m) (ENNReal.ofReal_pos.mpr (hRpos m)).ne' ENNReal.ofReal_ne_top

end ISDE
