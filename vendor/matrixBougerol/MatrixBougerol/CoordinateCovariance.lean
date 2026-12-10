module

public import MatrixBougerol.NoiseAlgebra
import Mathlib.Tactic.Ring

/-!
# Entrywise contractions of complex matrix noise

Finite sums over real and imaginary coordinate directions. These identities
do not assert quadratic variation or independence of stochastic processes.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace MatrixBougerol
namespace CoordinateCovariance

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem direction_mul_apply (p q : n) (b : Bool) (R : Matrix n n ℂ) (i j : n) :
    (NoiseAlgebra.direction (p, q, b) * R) i j =
      if p = i then (if b then Complex.I else 1) * R q j else 0 := by
  by_cases h : p = i
  · subst i
    simp [NoiseAlgebra.direction]
  · rw [ite_eq_right h]
    exact Matrix.single_mul_apply_of_ne _ p q i j (Ne.symm h) R

theorem phase_bilinear (u v : ℂ) :
    (Complex.I * u) * (Complex.I * v) + u * v = 0 := by
  calc
    _ = (Complex.I ^ 2 + 1) * (u * v) := by ring
    _ = 0 := by rw [Complex.I_sq]; simp

theorem phase_sesquilinear (u v : ℂ) :
    (Complex.I * u) * star (Complex.I * v) + u * star v = 2 * (star v * u) := by
  have hi : Complex.I * star Complex.I = 1 := by simp [Complex.star_def]
  calc
    _ = (Complex.I * star Complex.I + 1) * (star v * u) := by rw [star_mul]; ring
    _ = _ := by rw [hi]; ring

/-- Vanishing complex bilinear contraction, including distinct entries and
distinct right multipliers. -/
theorem bilinear_contraction (R S : Matrix n n ℂ) (i j k l : n) :
    ∑ a : n × n × Bool,
      (NoiseAlgebra.direction a * R) i j * (NoiseAlgebra.direction a * S) k l = 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, direction_mul_apply,
    Bool.false_eq_true, ↓reduceIte, one_mul]
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  by_cases hi : p = i
  · subst p
    by_cases hk : i = k
    · subst k
      simpa only [↓reduceIte] using phase_bilinear (R q j) (S q l)
    · simp [hk]
  · simp [hi]

/-- Sesquilinear contraction. The Gram matrix is `S* R`, with row/column
order made explicit; this matters for the normalization in Proposition 2.3. -/
theorem sesquilinear_contraction (R S : Matrix n n ℂ) (i j k l : n) :
    ∑ a : n × n × Bool,
      (NoiseAlgebra.direction a * R) i j * star ((NoiseAlgebra.direction a * S) k l) =
      if i = k then 2 * (Sᴴ * R) l j else 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, direction_mul_apply,
    Bool.false_eq_true, ↓reduceIte, one_mul]
  have hp (p q : n) :
      (if p = i then Complex.I * R q j else 0) *
          star (if p = k then Complex.I * S q l else 0) +
        (if p = i then 1 * R q j else 0) *
          star (if p = k then 1 * S q l else 0) =
      if p = i ∧ p = k then 2 * (star (S q l) * R q j) else 0 := by
    by_cases hi : p = i
    · subst p
      by_cases hk : i = k
      · subst k
        simpa only [↓reduceIte, and_self, one_mul] using phase_sesquilinear (R q j) (S q l)
      · simp [hk]
    · simp [hi]
  trans ∑ p : n, ∑ q : n,
    if p = i ∧ p = k then 2 * (star (S q l) * R q j) else 0
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    simpa only [one_mul] using hp p q
  by_cases h : i = k
  · subst k
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  · have hh : ∀ p : n, ¬ (p = i ∧ p = k) := fun _ hp => h (hp.1.symm.trans hp.2)
    simp [h, hh]

/-- Two disjoint sets of real coordinate directions have additive Gram
matrices. In a stochastic application the drivers must separately be proved
independent; the direct sum here is only the deterministic coordinate space. -/
def combinedDirection (R S : Matrix n n ℂ)
    (a : (n × n × Bool) ⊕ (n × n × Bool)) : Matrix n n ℂ :=
  a.elim (fun b => NoiseAlgebra.direction b * R) (fun b => NoiseAlgebra.direction b * S)

theorem combined_bilinear (R S : Matrix n n ℂ) (i j k l : n) :
    ∑ a, combinedDirection R S a i j * combinedDirection R S a k l = 0 := by
  simp only [Fintype.sum_sum_type, combinedDirection, Sum.elim_inl, Sum.elim_inr,
    bilinear_contraction, add_zero]

theorem combined_sesquilinear (R S : Matrix n n ℂ) (i j k l : n) :
    ∑ a, combinedDirection R S a i j * star (combinedDirection R S a k l) =
      if i = k then 2 * (Rᴴ * R + Sᴴ * S) l j else 0 := by
  simp only [Fintype.sum_sum_type, combinedDirection, Sum.elim_inl, Sum.elim_inr,
    sesquilinear_contraction]
  by_cases h : i = k <;> simp [h, mul_add]

end CoordinateCovariance
end MatrixBougerol
