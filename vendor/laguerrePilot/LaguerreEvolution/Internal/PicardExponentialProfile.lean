module

public import LaguerreEvolution.Internal.CoupledProfileDifferenceBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! A literal exponential weight with actual integral/contraction bounds on
ANY finite horizon. There is no small-horizon hypothesis. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def picardExponentialRate (n : ℕ) (Lb Lσ : ℝ≥0) (T : ℝ≥0) : ℝ :=
  1 + 8 * (n : ℝ) * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2)

lemma picardExponentialRate_pos (n : ℕ) (Lb Lσ : ℝ≥0) (T : ℝ≥0) :
    0 < picardExponentialRate n Lb Lσ T := by
  unfold picardExponentialRate
  positivity

lemma picardExponentialRate_small (n : ℕ) (Lb Lσ : ℝ≥0) (T : ℝ≥0) :
    2 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n /
      picardExponentialRate n Lb Lσ T ≤ 1 / 4 := by
  apply (div_le_iff₀ (picardExponentialRate_pos n Lb Lσ T)).mpr
  unfold picardExponentialRate
  nlinarith

lemma integral_exponential_profile (ρ : ℝ) (hρ : 0 < ρ) (T : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (ρ * r)) = (Real.exp (ρ * T) - 1) / ρ := by
  rw [← intervalIntegral.integral_of_le T.coe_nonneg]
  rw [intervalIntegral.integral_comp_mul_left _ (ne_of_gt hρ)]
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  ring

lemma picard_exponential_profile_step (n : ℕ) (Lb Lσ : ℝ≥0) (T : ℝ≥0)
    (A : ℝ) (hA : 0 ≤ A) (k : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
    let ρ := picardExponentialRate n Lb Lσ T
    2 * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n *
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A * Real.exp (ρ * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k) ≤
        A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ (k + 1) := by
  dsimp only
  let ρ := picardExponentialRate n Lb Lσ T
  let C := A * (1 / 4 : ℝ) ^ k
  have hρ : 0 < ρ := picardExponentialRate_pos n Lb Lσ T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hi : (∫ r in Ioc (0 : ℝ) (t : ℝ), A * Real.exp (ρ * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k) =
      C * ((Real.exp (ρ * t) - 1) / ρ) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), C * Real.exp (ρ * r) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.coe_toNNReal r (le_of_lt hr.1)]
        dsimp only [C]
        ring
      _ = _ := by rw [integral_const_mul, integral_exponential_profile ρ hρ t]
  have hib : (∫ r in Ioc (0 : ℝ) (t : ℝ), A * Real.exp (ρ * (r.toNNReal : ℝ)) * (1 / 4 : ℝ) ^ k) ≤
      C * Real.exp (ρ * t) / ρ := by
    rw [hi]
    calc
      _ = (C * (Real.exp (ρ * t) - 1)) / ρ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hC]) hρ.le
  calc
    _ ≤ 2 * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n * (C * Real.exp (ρ * t) / ρ) :=
      mul_le_mul_of_nonneg_left hib (by positivity)
    _ ≤ 2 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n * (C * Real.exp (ρ * t) / ρ) := by
      gcongr
    _ = (2 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n / ρ) * (C * Real.exp (ρ * t)) := by ring
    _ ≤ (1 / 4 : ℝ) * (C * Real.exp (ρ * t)) :=
      mul_le_mul_of_nonneg_right (picardExponentialRate_small n Lb Lσ T) (by positivity)
    _ = _ := by dsimp only [C]; rw [pow_succ]; ring

end LaguerreGeneral.Internal
