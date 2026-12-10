module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Bounded falling-factorial ratios in the two actual adjacent polynomial scaling sequences. -/

public section
noncomputable section
open Filter Topology
namespace CauchyMoments

@[expose] def jacobiFallingRatio (N d k : ℕ) : ℝ :=
  ((N+d).descFactorial k:ℝ)/((N+1:ℕ):ℝ)^k

theorem jacobiFallingRatio_nonneg (N d k : ℕ) : 0≤jacobiFallingRatio N d k := by
  unfold jacobiFallingRatio
  positivity

theorem jacobiFallingRatio_le_one (N d k : ℕ) (hd : d≤1) : jacobiFallingRatio N d k≤1 := by
  have h : (N+d).descFactorial k≤(N+1)^k :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_left hd N) k)
  apply (div_le_one (by positivity : (0:ℝ)<((N+1:ℕ):ℝ)^k)).mpr
  exact_mod_cast h

theorem tendsto_jacobiFallingRatio (d k : ℕ) :
    Tendsto (fun N : ℕ => jacobiFallingRatio N d k) atTop (𝓝 1) := by
  induction k with
  | zero => simpa only [jacobiFallingRatio,Nat.descFactorial_zero,Nat.cast_one,pow_zero,div_one] using tendsto_const_nhds
  | succ k ih =>
    have ht : Tendsto (fun N : ℕ => (((N:ℝ)+(d:ℝ)-(k:ℝ))/((N:ℝ)+1))) atTop (𝓝 1) := by
      have h := tendsto_add_mul_div_add_mul_atTop_nhds ((d:ℝ)-(k:ℝ)) 1 1 (d := (1:ℝ)) (by norm_num)
      norm_num only [one_mul,div_one] at h
      apply h.congr'
      exact Eventually.of_forall (fun N => by dsimp; congr 1 <;> ring)
    have h := ih.mul ht
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    unfold jacobiFallingRatio
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : k≤N+d),
      Nat.cast_add,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp

theorem jacobiFallingRatio_eq_zero (N d k : ℕ) (hk : N+d<k) : jacobiFallingRatio N d k=0 := by
  rw [jacobiFallingRatio,(Nat.descFactorial_eq_zero_iff_lt).mpr hk,Nat.cast_zero,zero_div]

end CauchyMoments
end
