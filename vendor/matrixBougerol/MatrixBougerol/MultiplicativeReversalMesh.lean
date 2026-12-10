module

public import MatrixBougerol.DeterministicItoReversal
public import MatrixBougerol.CanonicalItoTimeShift
public import Mathlib.Data.Matrix.Basic

/-! Exact reflection algebra for literal finite matrix sums. No stochastic
process law, adaptation, integral, or covariance premise is used here. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace MatrixBougerol.MultiplicativeReversalMesh

variable {d : Type*} [Fintype d]

noncomputable def leftSum (M W : ℝ≥0 → Matrix d d ℂ) (s u : ℝ≥0) (n : ℕ) : Matrix d d ℂ :=
  ∑ k ∈ Finset.range (n+1), M (s+uniformItoTime u n k) *
    (W (s+uniformItoTime u n (k+1))-W (s+uniformItoTime u n k))

noncomputable def rightSum (M W : ℝ≥0 → Matrix d d ℂ) (s u : ℝ≥0) (n : ℕ) : Matrix d d ℂ :=
  ∑ k ∈ Finset.range (n+1), M (s+uniformItoTime u n (k+1)) *
    (W (s+uniformItoTime u n (k+1))-W (s+uniformItoTime u n k))

noncomputable def mixedSum (M W : ℝ≥0 → Matrix d d ℂ) (s u : ℝ≥0) (n : ℕ) : Matrix d d ℂ :=
  ∑ k ∈ Finset.range (n+1), (M (s+uniformItoTime u n (k+1))-M (s+uniformItoTime u n k)) *
    (W (s+uniformItoTime u n (k+1))-W (s+uniformItoTime u n k))

def reverseMatrix (C : Matrix d d ℂ) (M : ℝ≥0 → Matrix d d ℂ) (T : ℝ≥0) :
    ℝ≥0 → Matrix d d ℂ := fun t => C*M (T-t)

def reverseDriver (W : ℝ≥0 → Matrix d d ℂ) (T : ℝ≥0) :
    ℝ≥0 → Matrix d d ℂ := fun t => W (T-t)-W T

lemma rightSum_eq_left_add_mixed (M W : ℝ≥0 → Matrix d d ℂ) (s u : ℝ≥0) (n : ℕ) :
    rightSum M W s u n = leftSum M W s u n + mixedSum M W s u n := by
  simp only [rightSum, leftSum, mixedSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sub_mul, add_sub_cancel]

/-- The reflected endpoint is the original offset endpoint, including both
ends of a prefix interval. -/
lemma uniform_offset_reflect (T u : ℝ≥0) (hu : u ≤ T) (n i : ℕ) (hi : i ≤ n+1) :
    T-uniformItoTime u n i = (T-u)+uniformItoTime u n (n+1-i) := by
  rw [← DeterministicItoReversal.uniformItoTime_reflect u n i hi]
  apply NNReal.eq
  rw [NNReal.coe_sub ((uniformItoTime_le u n i hi).trans hu), NNReal.coe_add,
    NNReal.coe_sub hu, NNReal.coe_sub (uniformItoTime_le u n i hi)]
  ring

/-- The forward left sum becomes the negative reversed right sum. -/
theorem leftSum_reflection (C : Matrix d d ℂ) (M W : ℝ≥0 → Matrix d d ℂ)
    (T u : ℝ≥0) (hu : u ≤ T) (n : ℕ) :
    C*leftSum M W (T-u) u n =
      -rightSum (reverseMatrix C M T) (reverseDriver W T) 0 u n := by
  simp only [leftSum, rightSum, Finset.mul_sum, zero_add]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hni : n+1-1-i = n-i := by omega
  simp only [hni, reverseMatrix, reverseDriver]
  rw [uniform_offset_reflect T u hu n i hin.step,
    uniform_offset_reflect T u hu n (i+1) (Nat.succ_le_succ hin)]
  have h₁ : n+1-i = n-i+1 := by omega
  have h₂ : n+1-(i+1) = n-i := by omega
  rw [h₁,h₂]
  simp only [sub_sub_sub_cancel_right, mul_sub, neg_sub, Matrix.mul_assoc]

/-- Both reversed increments change sign, so the mixed reflection has a
positive sign. Matrix factors retain their original order. -/
theorem mixedSum_reflection (C : Matrix d d ℂ) (M W : ℝ≥0 → Matrix d d ℂ)
    (T u : ℝ≥0) (hu : u ≤ T) (n : ℕ) :
    mixedSum (reverseMatrix C M T) (reverseDriver W T) 0 u n =
      C*mixedSum M W (T-u) u n := by
  simp only [mixedSum, zero_add, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hni : n+1-1-i = n-i := by omega
  simp only [hni, reverseMatrix, reverseDriver]
  have hk : n-i ≤ n := Nat.sub_le n i
  rw [uniform_offset_reflect T u hu n (n-i) hk.step,
    uniform_offset_reflect T u hu n (n-i+1) (Nat.succ_le_succ hk)]
  have h₁ : n+1-(n-i) = i+1 := by omega
  have h₂ : n+1-(n-i+1) = i := by omega
  rw [h₁,h₂]
  simp only [sub_sub_sub_cancel_right, sub_mul, mul_sub, Matrix.mul_assoc]
  abel

/-- Exact finite identity used before passage to stochastic limits. -/
theorem leftSum_reflection_with_mixed (C : Matrix d d ℂ) (M W : ℝ≥0 → Matrix d d ℂ)
    (T u : ℝ≥0) (hu : u ≤ T) (n : ℕ) :
    C*leftSum M W (T-u) u n =
      -leftSum (reverseMatrix C M T) (reverseDriver W T) 0 u n -
        C*mixedSum M W (T-u) u n := by
  rw [leftSum_reflection C M W T u hu n, rightSum_eq_left_add_mixed,
    mixedSum_reflection C M W T u hu n]
  abel

end MatrixBougerol.MultiplicativeReversalMesh
