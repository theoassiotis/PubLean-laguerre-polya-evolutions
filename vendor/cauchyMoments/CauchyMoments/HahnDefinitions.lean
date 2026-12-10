/- Finite-sum continuous-Hahn data for equation (7) of arXiv:2009.04752v2. -/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The terminating real hypergeometric polynomial

For the source parameters a=c=1 and b=d=s+1/2, substitute k=ix-1.
The 3F2 series then uses the rising-factorial polynomial (k+2)_j.
The positive-parameter proof restricts the public domain so no singular
denominator is given a totalized off-source meaning.
-/

public section
noncomputable section

open Polynomial

namespace CauchyMoments

/-- The polynomial (k+2)_j in the source's exponent variable k. -/
@[expose] def risingBasis (j : ℕ) : ℝ[X] :=
  (ascPochhammer ℝ j).comp (X + 2)

/-- The coefficient of (k+2)_j in the terminating 3F2 series of equation (7). -/
@[expose] def hahnCoefficient (s : ℝ) (_hs : 0 < s) (n j : ℕ) : ℝ :=
  (ascPochhammer ℝ j).eval (-(n : ℝ)) *
    (ascPochhammer ℝ j).eval ((n : ℝ) + 2 * s + 2) /
  ((ascPochhammer ℝ j).eval 2 *
    (ascPochhammer ℝ j).eval (s + 3 / 2) * (j.factorial : ℝ))

/-- The terminating series, before the source's i^n and scalar prefactor. -/
@[expose] def hahnSeries (s : ℝ) (hs : 0 < s) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (hahnCoefficient s hs n j) * risingBasis j

/-- The real prefactor (2)_n(s+3/2)_n/n! in equation (7). -/
@[expose] def hahnScale (s : ℝ) (_hs : 0 < s) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (s + 3 / 2) /
    (n.factorial : ℝ)

/-- The real polynomial obtained by removing i^n and writing k=ix-1. -/
@[expose] def realHahnPolynomial (s : ℝ) (hs : 0 < s) (n : ℕ) : ℝ[X] :=
  C (hahnScale s hs n) * hahnSeries s hs n

theorem hahnCoefficient_denominator_pos (s : ℝ) (hs : 0 < s) (j : ℕ) :
    0 < (ascPochhammer ℝ j).eval 2 *
      (ascPochhammer ℝ j).eval (s + 3 / 2) * (j.factorial : ℝ) := by
  exact mul_pos (mul_pos (ascPochhammer_pos j 2 (by norm_num))
    (ascPochhammer_pos j (s + 3 / 2) (by linarith)))
    (by exact_mod_cast Nat.factorial_pos j)

theorem hahnCoefficient_denominator_ne_zero (s : ℝ) (hs : 0 < s) (j : ℕ) :
    (ascPochhammer ℝ j).eval 2 *
      (ascPochhammer ℝ j).eval (s + 3 / 2) * (j.factorial : ℝ) ≠ 0 :=
  ne_of_gt (hahnCoefficient_denominator_pos s hs j)

theorem hahnScale_pos (s : ℝ) (hs : 0 < s) (n : ℕ) :
    0 < hahnScale s hs n := by
  apply div_pos
  · exact mul_pos (ascPochhammer_pos n 2 (by norm_num))
      (ascPochhammer_pos n (s + 3 / 2) (by linarith))
  · exact_mod_cast Nat.factorial_pos n

end CauchyMoments

end
