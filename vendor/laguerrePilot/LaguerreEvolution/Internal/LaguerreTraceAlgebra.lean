module

public import LaguerreEvolution.Internal.LaguerreItoCoefficients
public import LaguerreGeneral.Internal.CharacteristicPairSums
import Mathlib.Tactic

/-! Source Step 2, equation (28), and literal trace/noise coefficients.
The reciprocal-pair cancellation explicitly requires distinct coordinates;
it is not asserted for the totalized source drift at a collision. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

def laguerreTrace (n : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, x i

def laguerreTraceDimension (n : ℕ) (d θ : ℝ) : ℝ :=
  θ * n * (d + 2 * ((n : ℝ) - 1))

lemma laguerre_interaction_pair (u v : ℝ) (huv : u ≠ v) :
    2 * u / (u - v) + 2 * v / (v - u) = 2 := by
  field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr huv.symm]
  ring

lemma laguerre_interaction_sum (n : ℕ) (x : Fin n → ℝ)
    (hx : Function.Injective x) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j)) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  rw [sum_erase_eq_sum_lt_pair_generic]
  have hp : (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (2 * x i / (x i - x j) + 2 * x j / (x j - x i))) =
      ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (2 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact laguerre_interaction_pair _ _ (hx.ne (ne_of_lt (Finset.mem_filter.mp hj).2))
  rw [hp]
  have hc := two_mul_sum_lt_const (Finset.univ : Finset (Fin n)) (1 : ℝ)
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hc
  rw [show (∑ i, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (2 : ℝ)) =
      2 * ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (1 : ℝ) by
    simp only [Finset.mul_sum, mul_one]]
  exact hc.symm

lemma laguerreItoDrift_sum (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) :
    (∑ i, laguerreItoDrift n d θ x i) = laguerreTraceDimension n d θ := by
  simp only [laguerreItoDrift, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    laguerre_interaction_sum n x hx, laguerreTraceDimension]
  ring

lemma laguerreTrace_nonneg (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ laguerreTrace n x := Finset.sum_nonneg fun i _ => hx i

lemma laguerreTrace_coordinate_le (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (i : Fin n) : x i ≤ laguerreTrace n x :=
  Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)

lemma laguerreItoDiffusion_sum_sq (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i, laguerreItoDiffusion (x i) ^ 2) = 4 * laguerreTrace n x := by
  simp only [laguerreItoDiffusion_sq _ (hx _), laguerreTrace, Finset.mul_sum]

lemma laguerreItoDiffusion_trace_bound (n : ℕ) (R : ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hR : laguerreTrace n x ≤ R) (i : Fin n) :
    ‖laguerreItoDiffusion (x i)‖ ≤ 2 * Real.sqrt R :=
  laguerreItoDiffusion_bound R (x i) (hx i)
    ((laguerreTrace_coordinate_le n x hx i).trans hR)

lemma laguerreTraceDimension_nonneg (n : ℕ) (d θ : ℝ)
    (hd : 0 ≤ d) (hθ : 0 ≤ θ) : 0 ≤ laguerreTraceDimension n d θ := by
  cases n with
  | zero => simp [laguerreTraceDimension]
  | succ n =>
    unfold laguerreTraceDimension
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    positivity

end LaguerreGeneral.Internal
