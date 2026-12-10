module

public import Mathlib.Analysis.Complex.Basic

/-! Dissipation of a finite complex vector under any permutation. This is a
finite algebraic energy identity, with no ODE, spectral-kernel or Bessel input. -/
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace OrbitalBeta.Foundations

lemma two_re_conj_mul_sub (a b : ℂ) :
    2*(conj a*(a-b)).re = ‖a-b‖^2+‖a‖^2-‖b‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Finite permutation dissipation equals half the sum of squared differences.
The permutation need not be an involution. -/
theorem sum_re_conj_mul_sub_permute_eq_half_sum_norm_sq {I : Type*} [Fintype I]
    (τ : Equiv.Perm I) (v : I → ℂ) :
    (∑ i : I, conj (v i)*(v i-v (τ i))).re =
      (1/2 : ℝ)*(∑ i : I, ‖v i-v (τ i)‖^2) := by
  have hs : (∑ i : I, ‖v (τ i)‖^2) = ∑ i : I, ‖v i‖^2 :=
    Equiv.sum_comp τ (fun i => ‖v i‖^2)
  have he : 2*(∑ i : I, conj (v i)*(v i-v (τ i))).re =
      ∑ i : I, ‖v i-v (τ i)‖^2 := by
    calc
      _ = ∑ i : I, 2*(conj (v i)*(v i-v (τ i))).re := by
        rw [Complex.re_sum, Finset.mul_sum]
      _ = ∑ i : I, (‖v i-v (τ i)‖^2+‖v i‖^2-‖v (τ i)‖^2) := by
        apply Finset.sum_congr rfl
        intro i _
        exact two_re_conj_mul_sub _ _
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
        ring
  linarith

/-- A finite permutation has nonnegative real dissipation on complex vectors. -/
theorem sum_re_conj_mul_sub_permute_nonneg {I : Type*} [Fintype I]
    (τ : Equiv.Perm I) (v : I → ℂ) :
    0 ≤ (∑ i : I, conj (v i)*(v i-v (τ i))).re := by
  rw [sum_re_conj_mul_sub_permute_eq_half_sum_norm_sq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)

end OrbitalBeta.Foundations
