/- Specialized continuous-Hahn polynomials, arXiv:2009.04752v2 equation (7). -/
module
public import CauchyMoments.HahnReflection
import CauchyMoments.HahnDegree
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# The complex-variable continuous-Hahn polynomial

The source parameters are a=c=1, b=d=s+1/2 with s>0. The definition is the
literal terminating sum; `continuousHahn_finite_formula` expands its real
coefficient casts into the source's complex rising-factorial quotients.
The proved correspondence retains both the phase i^n and k=ix-1.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

/-- Equation (7), specialized to the family used by Theorem 1.1. -/
@[expose] def continuousHahn (s : ℝ) (hs : 0 < s) (n : ℕ) : ℂ[X] :=
  C (Complex.I ^ n * (hahnScale s hs n : ℂ)) *
    ∑ j ∈ Finset.range (n + 1), C (hahnCoefficient s hs n j : ℂ) *
      (ascPochhammer ℂ j).comp (1 + C Complex.I * X)

theorem ofReal_ascPochhammer_eval (j : ℕ) (a : ℝ) :
    (((ascPochhammer ℝ j).eval a : ℝ) : ℂ) = (ascPochhammer ℂ j).eval (a : ℂ) := by
  have h := Polynomial.eval_map_apply (R := ℝ) (S := ℂ) (p := ascPochhammer ℝ j) Complex.ofRealHom a
  rw [ascPochhammer_map] at h
  exact h.symm

theorem hahnCoefficient_complex_formula (s : ℝ) (hs : 0 < s) (n j : ℕ) :
    (hahnCoefficient s hs n j : ℂ) =
    (ascPochhammer ℂ j).eval (-(n : ℂ)) *
      (ascPochhammer ℂ j).eval ((n : ℂ) + 2 * (s : ℂ) + 2) /
    ((ascPochhammer ℂ j).eval 2 *
      (ascPochhammer ℂ j).eval ((s : ℂ) + 3 / 2) * (j.factorial : ℂ)) := by
  simp only [hahnCoefficient, Complex.ofReal_div, Complex.ofReal_mul,
    ofReal_ascPochhammer_eval, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_ofNat]

theorem hahnScale_complex_formula (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnScale s hs n : ℂ) =
    (ascPochhammer ℂ n).eval 2 * (ascPochhammer ℂ n).eval ((s : ℂ) + 3 / 2) /
      (n.factorial : ℂ) := by
  simp only [hahnScale, Complex.ofReal_div, Complex.ofReal_mul,
    ofReal_ascPochhammer_eval, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]

theorem continuousHahn_finite_formula (s : ℝ) (hs : 0 < s) (n : ℕ) :
    continuousHahn s hs n =
    C (Complex.I ^ n * ((ascPochhammer ℂ n).eval 2 *
      (ascPochhammer ℂ n).eval ((s : ℂ) + 3 / 2) / (n.factorial : ℂ))) *
    ∑ j ∈ Finset.range (n + 1),
      C ((ascPochhammer ℂ j).eval (-(n : ℂ)) *
        (ascPochhammer ℂ j).eval ((n : ℂ) + 2 * (s : ℂ) + 2) /
        ((ascPochhammer ℂ j).eval 2 *
          (ascPochhammer ℂ j).eval ((s : ℂ) + 3 / 2) * (j.factorial : ℂ))) *
        (ascPochhammer ℂ j).comp (1 + C Complex.I * X) := by
  simp only [continuousHahn, hahnScale_complex_formula, hahnCoefficient_complex_formula]

theorem hahnCoefficient_eq_zero_of_lt (s : ℝ) (hs : 0 < s) (n j : ℕ) (h : n < j) :
    hahnCoefficient s hs n j = 0 := by
  simp only [hahnCoefficient, ascPochhammer_eval_neg_coe_nat_of_lt h, zero_mul, zero_div]

theorem risingBasis_map_comp (j : ℕ) :
    ((risingBasis j).map Complex.ofRealHom).comp (C Complex.I * X - 1) =
      (ascPochhammer ℂ j).comp (1 + C Complex.I * X) := by
  simp only [risingBasis, map_comp, ascPochhammer_map, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, comp_assoc, add_comp, X_comp, ofNat_comp]
  congr 1
  ring

theorem continuousHahn_eq_realHahn_comp (s : ℝ) (hs : 0 < s) (n : ℕ) :
    continuousHahn s hs n = C (Complex.I ^ n) *
      ((realHahnPolynomial s hs n).map Complex.ofRealHom).comp (C Complex.I * X - 1) := by
  simp only [continuousHahn, realHahnPolynomial, Polynomial.map_mul, mul_comp,
    Polynomial.map_C, C_comp, hahnSeries, Polynomial.map_sum, sum_comp]
  simp only [risingBasis_map_comp]
  rw [C_mul]
  change C (Complex.I ^ n) * C (hahnScale s hs n : ℂ) * _ =
    C (Complex.I ^ n) * (C (hahnScale s hs n : ℂ) * _)
  exact mul_assoc _ _ _

theorem continuousHahn_moment_variable (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (continuousHahn s hs n).comp (C (-Complex.I) * (X + 1)) =
      C (Complex.I ^ n) * (realHahnPolynomial s hs n).map Complex.ofRealHom := by
  rw [continuousHahn_eq_realHahn_comp, mul_comp, C_comp, comp_assoc]
  have hinverse : (C Complex.I * X - 1 : ℂ[X]).comp (C (-Complex.I) * (X+1)) = X := by
    simp only [sub_comp, mul_comp, C_comp, X_comp, one_comp]
    rw [← mul_assoc, ← C_mul]
    simp only [mul_neg, Complex.I_mul_I, neg_neg, C_1, one_mul, add_sub_cancel_right]
  rw [hinverse, comp_X]

theorem continuousHahn_eval_I (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (continuousHahn s hs n).eval Complex.I = Complex.I ^ n * (hahnScale s hs n : ℂ) := by
  rw [continuousHahn_eq_realHahn_comp, eval_mul, eval_C, eval_comp]
  have harg : (C Complex.I * X - 1 : ℂ[X]).eval Complex.I = Complex.ofRealHom (-2) := by
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, Complex.ofRealHom_eq_coe,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.I_mul_I]
    norm_num
  rw [harg, eval_map_apply, realHahnPolynomial_eval_neg_two]
  rfl

theorem continuousHahn_ne_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    continuousHahn s hs n ≠ 0 := by
  intro h
  have he := continuousHahn_eval_I s hs n
  rw [h, eval_zero] at he
  have hn := mul_ne_zero (pow_ne_zero n Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (hahnScale_pos s hs n)))
  exact hn he.symm

theorem natDegree_continuousHahn (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (continuousHahn s hs n).natDegree = n := by
  rw [continuousHahn_eq_realHahn_comp, natDegree_C_mul (pow_ne_zero n Complex.I_ne_zero),
    natDegree_comp, natDegree_map_eq_of_injective Complex.ofReal_injective,
    natDegree_realHahnPolynomial]
  have hlin : (C Complex.I * X - 1 : ℂ[X]).natDegree = 1 := by
    rw [show (1 : ℂ[X]) = C 1 by rfl, natDegree_sub_C,
      natDegree_C_mul_X _ Complex.I_ne_zero]
  rw [hlin, mul_one]

theorem continuousHahn_parity (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (continuousHahn s hs n).comp (-X) =
      C ((-1 : ℂ) ^ n) * continuousHahn s hs n := by
  have h := congrArg (fun p : ℝ[X] => p.map Complex.ofRealHom)
    (realHahnPolynomial_reflection s hs n)
  simp only [map_comp, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.map_mul, Polynomial.map_C,
    Complex.ofRealHom_eq_coe, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at h
  rw [continuousHahn_eq_realHahn_comp, mul_comp, C_comp, comp_assoc]
  have harg : (C Complex.I * X - 1 : ℂ[X]).comp (-X) =
      (-X-2 : ℂ[X]).comp (C Complex.I * X - 1) := by
    simp only [mul_comp, C_comp, X_comp, sub_comp, neg_comp, ofNat_comp, one_comp]
    ring
  rw [harg, ← comp_assoc, h, mul_comp, C_comp]
  ring

end CauchyMoments
end
