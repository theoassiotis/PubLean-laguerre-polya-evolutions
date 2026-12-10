module

public import LaguerreEvolution.Internal.GeometricProbabilityControl
import Mathlib.Tactic

/-! Literal collision scales and geometric probability control for cutoff families. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiCollisionScale (κ : ℝ) (k : ℕ) : ℝ :=
  (κ/2)*Real.exp (-(2 : ℝ)^k)
lemma jacobiCollisionScale_pos (κ : ℝ) (hκ : 0 < κ) (k : ℕ) :
    0 < jacobiCollisionScale κ k := mul_pos (half_pos hκ) (Real.exp_pos _)
lemma jacobiCollisionScale_le_half (κ : ℝ) (hκ : 0 ≤ κ) (k : ℕ) :
    jacobiCollisionScale κ k ≤ κ/2 := by
  exact mul_le_of_le_one_right (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
lemma jacobiCollisionScale_lt_one (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (k : ℕ) :
    jacobiCollisionScale κ k < 1 := (jacobiCollisionScale_le_half κ hκ k).trans_lt (by linarith only [hκ1])
lemma jacobiCollisionScale_antitone (κ : ℝ) (hκ : 0 ≤ κ) : Antitone (jacobiCollisionScale κ) := by
  intro k l hkl
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 2))
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkl))
lemma jacobiCollisionScale_neg_log_lower (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (k : ℕ) :
    (2 : ℝ)^k ≤ -Real.log (jacobiCollisionScale κ k) := by
  have hs : jacobiCollisionScale κ k ≤ Real.exp (-(2 : ℝ)^k) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hκ1])
  have hl := Real.log_le_log (jacobiCollisionScale_pos κ hκ k) hs
  rw [Real.log_exp] at hl
  linarith only [hl]
lemma real_measure_geometric_of_log_scale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (κ Q : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (k : ℕ)
    (hA : P.real A ≤ Q/(-Real.log (jacobiCollisionScale κ k))) :
    P.real A ≤ Q*(1/2 : ℝ)^k := by
  have hd := jacobiCollisionScale_neg_log_lower κ hκ hκ1 k
  have hp : 0 < (2 : ℝ)^k := by positivity
  have hden : 0 < -Real.log (jacobiCollisionScale κ k) := hp.trans_le hd
  have hmul := (le_div_iff₀ hden).mp hA
  have hh : P.real A*(2 : ℝ)^k ≤ Q :=
    (mul_le_mul_of_nonneg_left hd (measureReal_nonneg)).trans hmul
  have he : Q/(2 : ℝ)^k=Q*(1/2 : ℝ)^k := by rw [div_eq_mul_inv,← inv_pow]; norm_num
  exact ((le_div_iff₀ hp).mpr hh).trans_eq he
lemma ae_eventually_notMem_of_half_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A : ℕ → Set Ω) (Q : ℝ) (hQ : 0 ≤ Q)
    (hA : ∀ k,P.real (A k) ≤ Q*(1/2 : ℝ)^k) :
    ∀ᵐ ω ∂P,∀ᶠ k in atTop,ω ∉ A k := by
  apply ae_eventually_notMem_of_geometric_probability A (Real.toNNReal Q)
  intro k
  rw [Real.coe_toNNReal Q hQ]
  exact (mul_le_of_le_one_left measureReal_nonneg
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) ≤ 1))).trans (hA k)

end LaguerreGeneral.Internal
