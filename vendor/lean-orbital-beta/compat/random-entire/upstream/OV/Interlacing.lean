module

public import OV.Definitions

/-!
# Interlacing arrays and the scaling in Theorem 4.3

Assiotis 2202.03362v3, §4.1, and Assiotis–Najnudel 1905.08684v2,
Definitions 1.1, 1.6, 2.1, 2.2. The raw rows interlace. Normalising each
row by its own size does not assert interlacing of the normalised rows.
-/

@[expose] public section

open Finset

namespace OV

/-- `y₁ ≥ x₁ ≥ y₂ ≥ ⋯ ≥ x_N ≥ y_{N+1}`, with zero-based indices. -/
def Interlaces {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) : Prop :=
  ∀ i : Fin N, y.x i.castSucc ≥ x.x i ∧ x.x i ≥ y.x i.succ

/-- Infinite raw interlacing array. The empty zeroth row is harmless. -/
structure InterlacingArray where
  row : (N : ℕ) → Tuple N
  interlaces : ∀ N, Interlaces (row N) (row (N + 1))

namespace Tuple

/-- Row divided by its size, as required before applying Proposition 2.5.
The `N = 0` row is empty and the definition needs no division convention hypothesis. -/
noncomputable def normalize {N : ℕ} (a : Tuple N) : Tuple N where
  x i := a.x i / (N : ℝ)
  ordered := fun _ _ hij => div_le_div_of_nonneg_right (a.ordered hij) (Nat.cast_nonneg N)

private theorem max_div_zero (t r : ℝ) (hr : 0 ≤ r) :
    max (t / r) 0 = max t 0 / r := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, max_eq_right (div_nonpos_of_nonpos_of_nonneg ht hr), zero_div]
  · rw [max_eq_left ht, max_eq_left (div_nonneg ht hr)]

/-- Positive O–V coordinates of Assiotis–Najnudel Definition 2.1. -/
theorem normalize_pos {N : ℕ} (a : Tuple N) (i : ℕ) :
    a.normalize.pos i = a.pos i / (N : ℝ) := by
  by_cases hi : i < N
  · simp only [pos, dite_eq_left hi, normalize]
    exact max_div_zero _ _ (Nat.cast_nonneg N)
  · simp [pos, hi]

/-- Negative O–V magnitudes, including reversed indices and zero padding. -/
theorem normalize_neg {N : ℕ} (a : Tuple N) (i : ℕ) :
    a.normalize.neg i = a.neg i / (N : ℝ) := by
  by_cases hi : i < N
  · simp only [neg, dite_eq_left hi, normalize, ← neg_div]
    exact max_div_zero _ _ (Nat.cast_nonneg N)
  · simp [neg, hi]

theorem normalize_sum {N : ℕ} (a : Tuple N) :
    a.normalize.sum = a.sum / (N : ℝ) := by
  simp only [sum, normalize, Finset.sum_div]

theorem normalize_sumSq {N : ℕ} (a : Tuple N) :
    a.normalize.sumSq = a.sumSq / (N : ℝ) ^ 2 := by
  simp only [sumSq, normalize, div_pow, Finset.sum_div]

/-- Equation (14) is Ψ_N(z/N), equivalently the polynomial of the normalised row. -/
theorem normalize_polynomial {N : ℕ} (a : Tuple N) (z : ℂ) :
    a.normalize.polynomial z = a.polynomial (z / (N : ℂ)) := by
  unfold polynomial normalize
  apply Finset.prod_congr rfl
  intro i _
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  simp only [div_eq_mul_inv]
  ring

end Tuple

namespace InterlacingArray

noncomputable def normalizedRows (a : InterlacingArray) (N : ℕ) : Tuple N :=
  (a.row N).normalize

/-- The scaled characteristic polynomial Ψ_N(z/N) in Theorem 4.3, equation (14). -/
noncomputable def scaledCharacteristic (a : InterlacingArray) (N : ℕ) (z : ℂ) : ℂ :=
  (a.row N).polynomial (z / (N : ℂ))

theorem scaledCharacteristic_eq (a : InterlacingArray) (N : ℕ) (z : ℂ) :
    a.scaledCharacteristic N z = ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)) := by
  unfold scaledCharacteristic Tuple.polynomial
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- Exact identification with the existing Proposition 2.5 definitions. -/
theorem normalizedRows_polynomial (a : InterlacingArray) (N : ℕ) :
    (a.normalizedRows N).polynomial = a.scaledCharacteristic N := by
  ext z
  exact (a.row N).normalize_polynomial z

/-- The O–V input of boundary Theorem 3.6, whose Definition 2.1 already includes
row-size normalisation, is exactly the input of Proposition 2.5 on divided rows. -/
theorem normalized_conditions_iff (a : InterlacingArray) (ω : Parameters) :
    Conditions a.normalizedRows ω ↔
      (∀ i, Filter.Tendsto (fun N => (a.row N).pos i / (N : ℝ)) Filter.atTop (nhds (ω.pos i))) ∧
      (∀ i, Filter.Tendsto (fun N => (a.row N).neg i / (N : ℝ)) Filter.atTop (nhds (ω.neg i))) ∧
      Filter.Tendsto (fun N => (a.row N).sum / (N : ℝ)) Filter.atTop (nhds ω.gamma1) ∧
      Filter.Tendsto (fun N => (a.row N).sumSq / (N : ℝ) ^ 2) Filter.atTop (nhds ω.delta) := by
  simp only [Conditions, normalizedRows, Tuple.normalize_pos, Tuple.normalize_neg,
    Tuple.normalize_sum, Tuple.normalize_sumSq]

end InterlacingArray
end OV
