module

public import LaguerreEvolution.Internal.SoftAbsoluteCurvature
import Mathlib.Tactic

/-! Explicit finite dyadic averages: the number of scales is always n+1. -/

@[expose] public section

open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def absoluteScale (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

noncomputable def dyadicAbsolute (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), softAbsolute (absoluteScale (k + 1)) x) / (n + 1 : ℝ)

noncomputable def dyadicAbsoluteSlope (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), softAbsoluteSlope (absoluteScale (k + 1)) x) / (n + 1 : ℝ)

noncomputable def dyadicAbsoluteCurvature (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), softAbsoluteCurvature (absoluteScale (k + 1)) x) / (n + 1 : ℝ)

lemma absoluteScale_pos (k : ℕ) : 0 < absoluteScale k := by
  unfold absoluteScale
  positivity

lemma absoluteScale_succ (k : ℕ) : 2 * absoluteScale (k + 1) = absoluteScale k := by
  simp only [absoluteScale, pow_succ]
  ring

lemma absoluteScale_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, absoluteScale (k + 1)) = 1 - absoluteScale N := by
  induction N with
  | zero => simp [absoluteScale]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    linarith [absoluteScale_succ N]

lemma contDiff_dyadicAbsolute (n : ℕ) : ContDiff ℝ 2 (dyadicAbsolute n) := by
  exact (ContDiff.sum fun k _ => contDiff_softAbsolute _ (absoluteScale_pos _)).div_const _

lemma hasDerivAt_dyadicAbsolute (n : ℕ) (x : ℝ) :
    HasDerivAt (dyadicAbsolute n) (dyadicAbsoluteSlope n x) x := by
  exact (HasDerivAt.fun_sum fun k _ => hasDerivAt_softAbsolute _ x (absoluteScale_pos _)).div_const _

lemma deriv_dyadicAbsolute (n : ℕ) (x : ℝ) :
    deriv (dyadicAbsolute n) x = dyadicAbsoluteSlope n x :=
  (hasDerivAt_dyadicAbsolute n x).deriv

lemma hasDerivAt_dyadicAbsoluteSlope (n : ℕ) (x : ℝ) :
    HasDerivAt (dyadicAbsoluteSlope n) (dyadicAbsoluteCurvature n x) x := by
  exact (HasDerivAt.fun_sum fun k _ => hasDerivAt_softAbsoluteSlope _ x (absoluteScale_pos _)).div_const _

lemma iteratedDeriv_two_dyadicAbsolute (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (dyadicAbsolute n) x = dyadicAbsoluteCurvature n x := by
  have hfun : deriv (dyadicAbsolute n) = dyadicAbsoluteSlope n :=
    funext fun y => deriv_dyadicAbsolute n y
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun]
  exact (hasDerivAt_dyadicAbsoluteSlope n x).deriv

lemma dyadicAbsolute_zero (n : ℕ) : dyadicAbsolute n 0 = 0 ∧ dyadicAbsoluteSlope n 0 = 0 := by
  constructor
  · simp [dyadicAbsolute, softAbsolute, Real.sqrt_sq (absoluteScale_pos _).le]
  · simp [dyadicAbsoluteSlope, softAbsoluteSlope]

end LaguerreGeneral.Internal
