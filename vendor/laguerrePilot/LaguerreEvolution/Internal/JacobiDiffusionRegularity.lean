module

public import LaguerreEvolution.Internal.JacobiItoCoefficients
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-! The literal Jacobi diffusion has the squared one-half-Hölder bound needed
by a pathwise uniqueness argument, including both physical endpoints. -/

public section

open Set

namespace LaguerreGeneral.Internal

lemma sqrt_sub_sq_le_abs_sub (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ |u - v| := by
  have hsu := Real.sq_sqrt hu
  have hsv := Real.sq_sqrt hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (Real.sqrt_nonneg u)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvu) (Real.sqrt_nonneg v)
    nlinarith

lemma jacobi_variance_abs_sub_le (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |x * (1 - x) - y * (1 - y)| ≤ |x - y| := by
  have hb : |1 - x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
  calc
    |x * (1 - x) - y * (1 - y)| = |x - y| * |1 - x - y| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = |x - y| := mul_one _

lemma jacobiItoDiffusion_sub_sq_le (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    (jacobiItoDiffusion x - jacobiItoDiffusion y) ^ 2 ≤ 4 * |x - y| := by
  have hs := sqrt_sub_sq_le_abs_sub (x * (1 - x)) (y * (1 - y))
    (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
  have hq := jacobi_variance_abs_sub_le x y hx hy
  dsimp only [jacobiItoDiffusion]
  nlinarith

lemma jacobiItoDiffusion_sum_sub_sq_le (n : ℕ) (x y : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (hy : y ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, (jacobiItoDiffusion (x i) - jacobiItoDiffusion (y i)) ^ 2) ≤ 4 * ∑ i, |x i - y i| := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => jacobiItoDiffusion_sub_sq_le (x i) (y i) ⟨hx.1 i, hx.2 i⟩ ⟨hy.1 i, hy.2 i⟩

lemma jacobiItoDiffusion_endpoints : jacobiItoDiffusion 0 = 0 ∧ jacobiItoDiffusion 1 = 0 := by
  simp [jacobiItoDiffusion]

lemma jacobiItoDrift_at_zero (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hi : x i = 0) : jacobiItoDrift n a b θ x i = 2 * θ * a := by
  simp [jacobiItoDrift, hi]

lemma jacobiItoDrift_at_one (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hi : x i = 1) : jacobiItoDrift n a b θ x i = -(2 * θ * b) := by
  simp only [jacobiItoDrift, hi, sub_self, mul_zero, zero_div, Finset.sum_const_zero, mul_one, add_zero]
  ring

lemma jacobiItoDrift_endpoint_inward (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (x : Fin n → ℝ) (i : Fin n) :
    (x i = 0 → 0 ≤ jacobiItoDrift n a b θ x i) ∧
      (x i = 1 → jacobiItoDrift n a b θ x i ≤ 0) := by
  constructor
  · intro hi
    rw [jacobiItoDrift_at_zero n a b θ x i hi]
    positivity
  · intro hi
    rw [jacobiItoDrift_at_one n a b θ x i hi]
    exact neg_nonpos.mpr (by positivity)

end LaguerreGeneral.Internal
