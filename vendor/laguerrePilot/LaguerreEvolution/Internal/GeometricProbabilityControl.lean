module

public import LaguerreEvolution.Internal.MeanSquareIntegralBounds
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic

/-! Produced L¹ rates and summable bad-event bounds for Picard convergence. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma integral_norm_le_sqrt_geometric_energy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Ω → ℝ) (hF : MemLp F 2 P)
    (C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (he : (∫ ω, F ω ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ n) :
    (∫ ω, ‖F ω‖ ∂P) ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n := by
  have hs := sq_integral_le_realMeasure_mul_integral_sq P (fun ω => ‖F ω‖) hF.norm
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hs
  have hp : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  apply (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hC, hp]
  exact hs.trans he

lemma ae_eventually_notMem_of_geometric_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A : ℕ → Set Ω) (C : ℝ≥0)
    (hA : ∀ n, (3 / 4 : ℝ) ^ n * P.real (A n) ≤ (C : ℝ) * (1 / 2 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  have hb (n) : P.real (A n) ≤ (C : ℝ) * (2 / 3 : ℝ) ^ n := by
    apply (mul_le_mul_iff_left₀ (show 0 < (3 / 4 : ℝ) ^ n by positivity)).mp
    have heq : ((C : ℝ) * (2 / 3 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n = (C : ℝ) * (1 / 2 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [heq]
    simpa only [mul_comm (P.real (A n))] using hA n
  have hbe (n) : P (A n) ≤ (((C * (2 / 3 : ℝ≥0) ^ n) : ℝ≥0) : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.coe_ne_top).mp
    simpa only [measureReal_def, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_ofNat] using hb n
  have hsum : Summable (fun n : ℕ => ((C * (2 / 3 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
    exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)).mul_left (C : ℝ)
  have hfinite : (∑' n, P (A n)) ≠ ∞ := ne_of_lt
    ((ENNReal.tsum_le_tsum hbe).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hsum)))
  exact ae_eventually_notMem hfinite

lemma ae_eventually_norm_small_of_geometric_energy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : ℕ → Ω → ℝ)
    (hF : ∀ n, MemLp (F n) 2 P) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n, (∫ ω, F n ω ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖F n ω‖ < (3 / 4 : ℝ) ^ n := by
  let A := fun n => {ω | (3 / 4 : ℝ) ^ n ≤ ‖F n ω‖}
  have hb := ae_eventually_notMem_of_geometric_probability A (Real.toNNReal (Real.sqrt C))
    (fun n => by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((hF n).norm.integrable (by norm_num)) _).trans
        (integral_norm_le_sqrt_geometric_energy (F n) (hF n) C hC n (he n)))
  exact hb.mono fun _ h => h.mono fun _ hn => lt_of_not_ge hn

end LaguerreGeneral.Internal
