module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A literal positive decreasing geometric selection below arbitrary positive
thresholds. No rate or selected approximation family is an input. -/

@[expose] public section

open Filter
open scoped Topology

namespace LaguerreGeneral.Internal

noncomputable def positiveThresholdSequence (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (τ 0/2) 1
  | k+1 => min (positiveThresholdSequence τ k/2) (min (τ (k+1)/2) ((1/4 : ℝ)^(k+1)))

lemma positiveThresholdSequence_pos (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    0 < positiveThresholdSequence τ k := by
  induction k with
  | zero => exact lt_min (div_pos (hτ 0) (by norm_num)) (by norm_num)
  | succ k hk =>
    exact lt_min (div_pos hk (by norm_num))
      (lt_min (div_pos (hτ (k+1)) (by norm_num)) (by positivity))

lemma positiveThresholdSequence_le_half_threshold (τ : ℕ → ℝ) (k : ℕ) :
    positiveThresholdSequence τ k ≤ τ k/2 := by
  cases k with
  | zero => exact min_le_left _ _
  | succ k => exact (min_le_right _ _).trans (min_le_left _ _)

lemma positiveThresholdSequence_le_threshold (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    positiveThresholdSequence τ k ≤ τ k := by
  exact (positiveThresholdSequence_le_half_threshold τ k).trans (by linarith only [hτ k])

lemma positiveThresholdSequence_le_geometric (τ : ℕ → ℝ) (k : ℕ) :
    positiveThresholdSequence τ k ≤ (1/4 : ℝ)^k := by
  cases k with
  | zero => exact min_le_right _ _
  | succ k => exact (min_le_right _ _).trans (min_le_right _ _)

lemma positiveThresholdSequence_half_decay (τ : ℕ → ℝ) (k : ℕ) :
    positiveThresholdSequence τ (k+1) ≤ positiveThresholdSequence τ k/2 := min_le_left _ _

lemma positiveThresholdSequence_antitone (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) :
    Antitone (positiveThresholdSequence τ) := by
  apply antitone_nat_of_succ_le
  intro k
  exact (positiveThresholdSequence_half_decay τ k).trans (by linarith only [positiveThresholdSequence_pos τ hτ k])

lemma positiveThresholdSequence_tendsto_zero (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) :
    Tendsto (positiveThresholdSequence τ) atTop (𝓝 0) := by
  exact squeeze_zero (fun k => (positiveThresholdSequence_pos τ hτ k).le)
    (positiveThresholdSequence_le_geometric τ)
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/4 : ℝ)| < 1))

end LaguerreGeneral.Internal
