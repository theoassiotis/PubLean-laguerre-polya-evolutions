module

public import LaguerreGeneral.Imports
import Mathlib.Tactic

public section

open scoped BigOperators

namespace LaguerreGeneral.Internal

/-- Finite algebra assembling coordinate drift and covariance corrections.
The hypotheses are explicit algebraic identities, to be discharged by the
proved source-coordinate calculations when used. -/
lemma finite_pair_correction (n : ℕ) {ι : Type*} (s : Finset ι)
    (u v t g : Fin n → ℝ) (U V H : Fin n → Fin n → ℝ)
    (c : ι → ℝ) (A : ι → Fin n → ℝ) (B : ι → Fin n → Fin n → ℝ)
    (hd : ∀ k, u k - v k - t k = -(∑ α ∈ s, c α * A α k))
    (hc : ∀ k l, V k l = U k l + ∑ α ∈ s, c α * B α k l) :
    ((∑ k : Fin n, u k * g k) + ∑ k : Fin n, ∑ l : Fin n, U k l * H k l) -
      ((∑ k : Fin n, v k * g k) + ∑ k : Fin n, ∑ l : Fin n, V k l * H k l) -
      (∑ k : Fin n, t k * g k) =
      -(∑ α ∈ s, c α * ((∑ k : Fin n, A α k * g k) +
        ∑ k : Fin n, ∑ l : Fin n, B α k l * H k l)) := by
  have hD : (∑ k : Fin n, (u k - v k - t k) * g k) =
      -(∑ α ∈ s, c α * ∑ k : Fin n, A α k * g k) := by
    simp_rw [hd]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hC : (∑ k : Fin n, ∑ l : Fin n, (U k l - V k l) * H k l) =
      -(∑ α ∈ s, c α * ∑ k : Fin n, ∑ l : Fin n, B α k l * H k l) := by
    have hdiff (k l : Fin n) : U k l - V k l = -(∑ α ∈ s, c α * B α k l) := by
      rw [hc]
      ring
    simp_rw [hdiff]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    congr 1
    calc
      _ = ∑ k : Fin n, ∑ α ∈ s, ∑ l : Fin n, c α * (B α k l * H k l) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  simp only [sub_mul, Finset.sum_sub_distrib] at hD hC
  simp only [mul_add, Finset.sum_add_distrib]
  linear_combination hD + hC

end LaguerreGeneral.Internal
