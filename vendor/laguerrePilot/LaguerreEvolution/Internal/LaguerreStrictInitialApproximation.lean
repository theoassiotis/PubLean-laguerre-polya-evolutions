module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Fast strictly ordered nonnegative approximations of every weak ordered
nonnegative initial state. There is no artificial upper endpoint. -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def laguerreStrictInitialState (n : ℕ) (x : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i => x i+(1/16 : ℝ)^k*(i.val : ℝ)

noncomputable def laguerreStrictInitialGap (k : ℕ) : ℝ := (1/16 : ℝ)^k

lemma laguerreStrictInitialGap_pos (k : ℕ) : 0 < laguerreStrictInitialGap k := by
  unfold laguerreStrictInitialGap
  positivity

lemma laguerreStrictInitialState_nonneg (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (k : ℕ) (i : Fin n) : 0 ≤ laguerreStrictInitialState n x k i := by
  unfold laguerreStrictInitialState
  exact add_nonneg (hx i) (by positivity)

lemma laguerreStrictInitialState_strictMono (n : ℕ) (x : Fin n → ℝ)
    (hx : Monotone x) (k : ℕ) : StrictMono (laguerreStrictInitialState n x k) := by
  intro i j hij
  have hji : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hε : 0 < (1/16 : ℝ)^k := by positivity
  have hh := mul_lt_mul_of_pos_left hji hε
  have hxij := hx hij.le
  dsimp only [laguerreStrictInitialState]
  linarith only [hh,hxij]

lemma laguerreStrictInitialState_gap (n : ℕ) (x : Fin n → ℝ)
    (hx : Monotone x) (k : ℕ) (i j : Fin n) (hij : i ≠ j) :
    laguerreStrictInitialGap k ≤ |laguerreStrictInitialState n x k i-laguerreStrictInitialState n x k j| := by
  have hf (i j : Fin n) (hij : i < j) : laguerreStrictInitialGap k ≤
      laguerreStrictInitialState n x k j-laguerreStrictInitialState n x k i := by
    have hd : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ (1/16 : ℝ)^k by positivity)
    have hxij := hx hij.le
    dsimp only [laguerreStrictInitialGap,laguerreStrictInitialState]
    nlinarith only [hh,hxij]
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hf i j h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (hf j i h).trans (le_abs_self _)

lemma laguerreStrictInitialState_l1 (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
    (∑ i, |laguerreStrictInitialState n x k i-x i|) ≤ (n : ℝ)^2*(1/16 : ℝ)^k := by
  have hp : 0 ≤ (1/16 : ℝ)^k := by positivity
  calc
    _ ≤ ∑ _i : Fin n, (n : ℝ)*(1/16 : ℝ)^k := Finset.sum_le_sum fun i _ => by
      rw [laguerreStrictInitialState,add_sub_cancel_left,abs_of_nonneg (mul_nonneg hp (Nat.cast_nonneg _))]
      have hi : (i.val : ℝ) ≤ n := Nat.cast_le.mpr i.is_lt.le
      exact (mul_le_mul_of_nonneg_left hi hp).trans_eq (by ring)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

lemma laguerreStrictInitialState_adjacent_l1 (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
    (∑ i, |laguerreStrictInitialState n x (k+1) i-laguerreStrictInitialState n x k i|) ≤
      2*(n : ℝ)^2*(1/16 : ℝ)^k := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    abs_sub_le (laguerreStrictInitialState n x (k+1) i) (x i) (laguerreStrictInitialState n x k i)
  rw [Finset.sum_add_distrib] at hh
  simp only [abs_sub_comm (x _)] at hh
  have h₁ := laguerreStrictInitialState_l1 n x (k+1)
  have h₀ := laguerreStrictInitialState_l1 n x k
  rw [show (1/16 : ℝ)^(k+1)=(1/16 : ℝ)^k*(1/16) by rw [pow_succ]] at h₁
  nlinarith only [hh,h₁,h₀,mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/16) k)]

lemma laguerreStrictInitialState_trace_bound (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
    laguerreTrace n (laguerreStrictInitialState n x k) ≤ laguerreTrace n x+(n : ℝ)^2 := by
  have hh : laguerreTrace n (laguerreStrictInitialState n x k)-laguerreTrace n x ≤
      ∑ i, |laguerreStrictInitialState n x k i-x i| := by
    rw [laguerreTrace,laguerreTrace,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => le_abs_self _
  have hp := mul_le_mul_of_nonneg_left
    (show (1/16 : ℝ)^k ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)) (sq_nonneg (n : ℝ))
  have hl := laguerreStrictInitialState_l1 n x k
  nlinarith only [hh,hl,hp]

lemma tendsto_laguerreStrictInitialState (n : ℕ) (x : Fin n → ℝ) :
    Tendsto (laguerreStrictInitialState n x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (tendsto_const_nhds (x := x i)).add
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1/16 : ℝ)‖ < 1)).mul_const (i.val : ℝ))
  simpa only [laguerreStrictInitialState,zero_mul,add_zero] using h

end LaguerreGeneral.Internal
