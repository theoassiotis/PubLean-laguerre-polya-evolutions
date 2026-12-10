module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Power-sum estimates for the two wavefunction ranges in Proposition 5.2. -/

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory Set

namespace InverseWishart

private theorem sum_shifted_rpow_le {p : ℝ} (hp : -1 < p) (hp' : p ≤ 0) (m : ℕ) :
    (∑ n ∈ range m, ((n + 1 : ℕ) : ℝ) ^ p) ≤ (m : ℝ) ^ (p + 1) / (p + 1) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 (m : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hanti : AntitoneOn (fun x : ℝ => x ^ p) (Ioc 0 (0 + (m : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos hx.1 hxy hp'
  have h := hanti.sum_le_integral_of_integrableOn
    (by simpa only [zero_add] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity : (0 : ℝ) ≤ m)).mp hint)
  rw [zero_add, integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0),
    sub_zero] at h
  simpa only [zero_add] using h

/-- An integral comparison that includes the singular endpoint when (-1<ple 0). -/
theorem sum_rpow_le_of_mem_interval {p : ℝ} (hp : -1 < p) (hp' : p ≤ 0)
    (s : Finset ℕ) (m : ℕ) (hs : ∀ n ∈ s, 0 < n ∧ n ≤ m) :
    (∑ n ∈ s, (n : ℝ) ^ p) ≤ (m : ℝ) ^ (p + 1) / (p + 1) := by
  have hsub : s ⊆ (range m).image Nat.succ := by
    intro n hn
    obtain ⟨hn0, hnm⟩ := hs n hn
    exact mem_image.mpr ⟨n - 1, mem_range.mpr (by omega), by omega⟩
  calc
    _ ≤ ∑ n ∈ (range m).image Nat.succ, (n : ℝ) ^ p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Real.rpow_nonneg (by positivity) _)
    _ = ∑ n ∈ range m, ((n + 1 : ℕ) : ℝ) ^ p :=
      sum_image Nat.succ_injective.injOn
    _ ≤ _ := sum_shifted_rpow_le hp hp' m

/-- Summing the small-argument power bound before integrating gives a (1/t) factor. -/
theorem sum_rpow_mul_le_inv {ν t : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) * t ≤ 1) :
    (∑ n ∈ s, (n : ℝ) ^ ν * t ^ ν) ≤ (min ν 0 + 1)⁻¹ / t := by
  let p := min ν 0
  have hp : -1 < p := lt_min hν (by norm_num)
  let m := ⌊t⁻¹⌋₊
  have hm : (m : ℝ) ≤ t⁻¹ := Nat.floor_le (inv_nonneg.mpr ht.le)
  have hsm (n) (hn : n ∈ s) : 0 < n ∧ n ≤ m := by
    obtain ⟨hn0, hn1⟩ := hs n hn
    refine ⟨hn0, Nat.le_floor ?_⟩
    rw [← one_div, le_div_iff₀ ht]
    exact hn1
  have hp' : p + 1 ≠ 0 := by linarith
  calc
    _ ≤ ∑ n ∈ s, (n : ℝ) ^ p * t ^ p := by
      apply sum_le_sum
      intro n hn
      have hnt : 0 < (n : ℝ) * t := mul_pos (by exact_mod_cast (hs n hn).1) ht
      rw [← Real.mul_rpow (by positivity : 0 ≤ (n : ℝ)) ht.le,
        ← Real.mul_rpow (by positivity : 0 ≤ (n : ℝ)) ht.le]
      exact Real.rpow_le_rpow_of_exponent_ge hnt (hs n hn).2 (min_le_left ..)
    _ = (∑ n ∈ s, (n : ℝ) ^ p) * t ^ p := (sum_mul ..).symm
    _ ≤ ((m : ℝ) ^ (p + 1) / (p + 1)) * t ^ p :=
      mul_le_mul_of_nonneg_right (sum_rpow_le_of_mem_interval hp (min_le_right ..) s m hsm)
        (Real.rpow_nonneg ht.le _)
    _ ≤ ((t⁻¹) ^ (p + 1) / (p + 1)) * t ^ p := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hm (by linarith))
          (by linarith)) (Real.rpow_nonneg ht.le _)
    _ = _ := by
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      calc
        _ = (t ^ (-(p + 1)) * t ^ p) / (p + 1) := by ring
        _ = _ := by
          rw [← Real.rpow_add ht, show -(p + 1) + p = -1 by ring, Real.rpow_neg_one]
          change t⁻¹ / (p + 1) = (p + 1)⁻¹ / t
          simp only [div_eq_mul_inv, mul_comm]

end InverseWishart
