module

public import LaguerreEvolution.Internal.PositiveThresholdSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Deterministic spatial/gap scales for simultaneous nonexplosion and
noncollision localization. No process or probability estimate is assumed. -/

@[expose] public section

open Filter
open scoped Topology

namespace LaguerreGeneral.Internal

def laguerreSpatialScale (S : ℝ) (k : ℕ) : ℝ := (S + 1) * (2 : ℝ)^k

noncomputable def laguerreGapThreshold (κ R : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.log R - (2 : ℝ)^k * (Real.log R + |Real.log κ| + 1))

noncomputable def laguerreGapScale (S κ : ℝ) : ℕ → ℝ :=
  positiveThresholdSequence (fun k => laguerreGapThreshold κ (laguerreSpatialScale S k) k)

lemma laguerreSpatialScale_one_le (S : ℝ) (hS : 0 ≤ S) (k : ℕ) :
    1 ≤ laguerreSpatialScale S k := by
  have hp : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hS1 : (1 : ℝ) ≤ S+1 := by linarith only [hS]
  change 1 ≤ (S+1)*2^k
  exact (by simpa only [one_mul] using mul_le_mul hS1 hp (by norm_num) (by positivity))

lemma laguerreSpatialScale_pos (S : ℝ) (hS : 0 ≤ S) (k : ℕ) :
    0 < laguerreSpatialScale S k := lt_of_lt_of_le zero_lt_one (laguerreSpatialScale_one_le S hS k)

lemma laguerreSpatialScale_initial_lt (S : ℝ) (hS : 0 ≤ S) (k : ℕ) :
    S < laguerreSpatialScale S k := by
  have hp : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ S+1 by linarith only [hS])
  change S < (S+1)*2^k
  nlinarith only [h]

lemma laguerreSpatialScale_monotone (S : ℝ) (hS : 0 ≤ S) :
    Monotone (laguerreSpatialScale S) := by
  intro j k hjk
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk) (by linarith only [hS])

lemma laguerreGapThreshold_pos (κ R : ℝ) (k : ℕ) :
    0 < laguerreGapThreshold κ R k := Real.exp_pos _

lemma laguerreGapThreshold_lt_radius (κ R : ℝ) (hR : 1 ≤ R) (k : ℕ) :
    laguerreGapThreshold κ R k < R := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hp : 0 < (2 : ℝ)^k := by positivity
  calc
    _ < Real.exp (Real.log R) := by
      apply Real.exp_lt_exp.mpr
      change Real.log R-2^k*(Real.log R+|Real.log κ|+1) < Real.log R
      nlinarith only [mul_pos hp (show 0 < Real.log R+|Real.log κ|+1 by positivity)]
    _ = R := Real.exp_log hR0

lemma laguerreGapThreshold_le_initial_gap (κ R : ℝ) (hκ : 0 < κ)
    (hR : 1 ≤ R) (k : ℕ) : laguerreGapThreshold κ R k ≤ κ := by
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hp : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ Real.log R+|Real.log κ|+1 by positivity)
  have ha : -Real.log κ ≤ |Real.log κ| := neg_le_abs _
  calc
    _ ≤ Real.exp (Real.log κ) := by
      apply Real.exp_le_exp.mpr
      change Real.log R-2^k*(Real.log R+|Real.log κ|+1) ≤ Real.log κ
      nlinarith only [hh,ha]
    _ = κ := Real.exp_log hκ

lemma laguerreGapThreshold_log_ratio (κ R η : ℝ) (k : ℕ) (hR : 1 ≤ R)
    (hη : 0 < η) (hητ : η ≤ laguerreGapThreshold κ R k) :
    (Real.log R-Real.log κ)/(Real.log R-Real.log η) ≤ (1/2 : ℝ)^k := by
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hτR := laguerreGapThreshold_lt_radius κ R hR k
  have hηR : η < R := hητ.trans_lt hτR
  have hd : 0 < Real.log R-Real.log η := sub_pos.mpr (Real.log_lt_log hη hηR)
  have he : Real.log (laguerreGapThreshold κ R k) =
      Real.log R-(2 : ℝ)^k*(Real.log R+|Real.log κ|+1) := Real.log_exp _
  have hlelog := Real.log_le_log hη hητ
  rw [he] at hlelog
  have hden : (2 : ℝ)^k*(Real.log R+|Real.log κ|+1) ≤ Real.log R-Real.log η := by
    linarith only [hlelog]
  have hp : (1/2 : ℝ)^k * (2 : ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ (1/2 : ℝ)^k by positivity)
  rw [← mul_assoc,hp,one_mul] at hm
  apply (div_le_iff₀ hd).mpr
  have ha : -Real.log κ ≤ |Real.log κ| := neg_le_abs _
  nlinarith only [hm,ha]

lemma laguerreGapScale_pos (S κ : ℝ) (k : ℕ) : 0 < laguerreGapScale S κ k :=
  positiveThresholdSequence_pos _ (fun k => laguerreGapThreshold_pos _ _ k) k

lemma laguerreGapScale_antitone (S κ : ℝ) : Antitone (laguerreGapScale S κ) :=
  positiveThresholdSequence_antitone _ (fun k => laguerreGapThreshold_pos _ _ k)

lemma laguerreGapScale_le_threshold (S κ : ℝ) (k : ℕ) :
    laguerreGapScale S κ k ≤ laguerreGapThreshold κ (laguerreSpatialScale S k) k :=
  positiveThresholdSequence_le_threshold _ (fun k => laguerreGapThreshold_pos _ _ k) k

lemma laguerreGapScale_le_initial_gap (S κ : ℝ) (hS : 0 ≤ S) (hκ : 0 < κ) (k : ℕ) :
    laguerreGapScale S κ k ≤ κ :=
  (laguerreGapScale_le_threshold S κ k).trans
    (laguerreGapThreshold_le_initial_gap κ _ hκ (laguerreSpatialScale_one_le S hS k) k)

lemma laguerreGapScale_lt_radius (S κ : ℝ) (hS : 0 ≤ S) (k : ℕ) :
    laguerreGapScale S κ k < laguerreSpatialScale S k :=
  (laguerreGapScale_le_threshold S κ k).trans_lt
    (laguerreGapThreshold_lt_radius κ _ (laguerreSpatialScale_one_le S hS k) k)

lemma laguerreGapScale_log_ratio (S κ : ℝ) (hS : 0 ≤ S) (k : ℕ) :
    (Real.log (laguerreSpatialScale S k)-Real.log κ)/
      (Real.log (laguerreSpatialScale S k)-Real.log (laguerreGapScale S κ k)) ≤ (1/2 : ℝ)^k :=
  laguerreGapThreshold_log_ratio κ _ _ k (laguerreSpatialScale_one_le S hS k)
    (laguerreGapScale_pos S κ k) (laguerreGapScale_le_threshold S κ k)

lemma laguerreSpatialScale_tail_bound (S A : ℝ) (hS : 0 ≤ S) (hA : 0 ≤ A) (k : ℕ) :
    A/laguerreSpatialScale S k ≤ A*(1/2 : ℝ)^k := by
  have hp : 0 < laguerreSpatialScale S k := laguerreSpatialScale_pos S hS k
  have hid : (1/2 : ℝ)^k*(2 : ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  apply (div_le_iff₀ hp).mpr
  unfold laguerreSpatialScale
  calc
    A ≤ A*(S+1) := by nlinarith only [mul_nonneg hA hS]
    _ = A*(1/2 : ℝ)^k*((S+1)*2^k) := by rw [show A*(1/2 : ℝ)^k*((S+1)*2^k)=A*(S+1)*((1/2 : ℝ)^k*2^k) by ring,hid,mul_one]

end LaguerreGeneral.Internal
