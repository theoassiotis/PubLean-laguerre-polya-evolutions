module

public import LaguerreEvolution.Internal.JacobiDiffusionRegularity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Literal smooth square-root absolute-value regularizers and their derivatives. -/

@[expose] public section

open Set

namespace LaguerreGeneral.Internal

noncomputable def softAbsolute (ε x : ℝ) : ℝ := Real.sqrt (x ^ 2 + ε ^ 2) - ε
noncomputable def softAbsoluteSlope (ε x : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + ε ^ 2)
noncomputable def softAbsoluteCurvature (ε x : ℝ) : ℝ := ε ^ 2 / Real.sqrt (x ^ 2 + ε ^ 2) ^ 3

lemma softAbsolute_radius_pos (ε x : ℝ) (hε : 0 < ε) : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := by
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε))

lemma softAbsolute_radius_bounds (ε x : ℝ) (hε : 0 < ε) :
    ε ≤ Real.sqrt (x ^ 2 + ε ^ 2) ∧ |x| ≤ Real.sqrt (x ^ 2 + ε ^ 2) ∧
      Real.sqrt (x ^ 2 + ε ^ 2) ≤ |x| + ε := by
  have hr : 0 ≤ x ^ 2 + ε ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨(Real.le_sqrt hε.le hr).mpr (by nlinarith [sq_nonneg x]),
    (Real.le_sqrt (abs_nonneg x) hr).mpr (by rw [sq_abs]; nlinarith [sq_nonneg ε]), ?_⟩
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (abs_nonneg x) hε.le, by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) hε.le]⟩

lemma softAbsolute_bounds (ε x : ℝ) (hε : 0 < ε) :
    0 ≤ softAbsolute ε x ∧ softAbsolute ε x ≤ |x| ∧ |x| - softAbsolute ε x ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := softAbsolute_radius_bounds ε x hε
  dsimp only [softAbsolute]
  constructor
  · linarith
  · constructor <;> linarith

lemma contDiff_softAbsolute (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 2 (softAbsolute ε) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => x ^ 2 + ε ^ 2) := (contDiff_id.pow 2).add contDiff_const
  exact (h.sqrt (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)).ne')).sub contDiff_const

lemma hasDerivAt_softAbsolute (ε x : ℝ) (hε : 0 < ε) :
    HasDerivAt (softAbsolute ε) (softAbsoluteSlope ε x) x := by
  have hr := softAbsolute_radius_pos ε x hε
  have h := ((((hasDerivAt_id x).pow 2).add_const (ε ^ 2)).sqrt
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)).ne').sub_const ε
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  have heq : 2 * x / (2 * Real.sqrt (x ^ 2 + ε ^ 2)) = softAbsoluteSlope ε x := by
    unfold softAbsoluteSlope
    field_simp
  rw [heq] at h
  exact h

lemma deriv_softAbsolute (ε x : ℝ) (hε : 0 < ε) :
    deriv (softAbsolute ε) x = softAbsoluteSlope ε x :=
  (hasDerivAt_softAbsolute ε x hε).deriv

lemma hasDerivAt_softAbsoluteSlope (ε x : ℝ) (hε : 0 < ε) :
    HasDerivAt (softAbsoluteSlope ε) (softAbsoluteCurvature ε x) x := by
  have hr := softAbsolute_radius_pos ε x hε
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg ε))
  have hroot := (((hasDerivAt_id x).pow 2).add_const (ε ^ 2)).sqrt
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)).ne'
  have h := (hasDerivAt_id x).div hroot hr.ne'
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul] at h
  have heq : (Real.sqrt (x ^ 2 + ε ^ 2) - x * (2 * x / (2 * Real.sqrt (x ^ 2 + ε ^ 2)))) /
      Real.sqrt (x ^ 2 + ε ^ 2) ^ 2 = softAbsoluteCurvature ε x := by
    unfold softAbsoluteCurvature
    field_simp
    nlinarith
  rw [heq] at h
  exact h

lemma iteratedDeriv_two_softAbsolute (ε x : ℝ) (hε : 0 < ε) :
    iteratedDeriv 2 (softAbsolute ε) x = softAbsoluteCurvature ε x := by
  have hfun : deriv (softAbsolute ε) = softAbsoluteSlope ε := funext fun y => deriv_softAbsolute ε y hε
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun]
  exact (hasDerivAt_softAbsoluteSlope ε x hε).deriv

lemma softAbsoluteSlope_abs_le_one (ε x : ℝ) (hε : 0 < ε) :
    |softAbsoluteSlope ε x| ≤ 1 := by
  have hr := softAbsolute_radius_pos ε x hε
  rw [softAbsoluteSlope, abs_div, abs_of_pos hr]
  exact (div_le_one hr).mpr (softAbsolute_radius_bounds ε x hε).2.1

lemma softAbsoluteCurvature_nonneg (ε x : ℝ) : 0 ≤ softAbsoluteCurvature ε x := by
  exact div_nonneg (sq_nonneg ε) (pow_nonneg (Real.sqrt_nonneg _) _)

lemma softAbsoluteCurvature_le (ε x : ℝ) (hε : 0 < ε) :
    softAbsoluteCurvature ε x ≤ 1 / ε := by
  have hr := softAbsolute_radius_pos ε x hε
  have he := (softAbsolute_radius_bounds ε x hε).1
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg ε))
  calc
    softAbsoluteCurvature ε x ≤ Real.sqrt (x ^ 2 + ε ^ 2) ^ 2 / Real.sqrt (x ^ 2 + ε ^ 2) ^ 3 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) (pow_nonneg hr.le _)
    _ = 1 / Real.sqrt (x ^ 2 + ε ^ 2) := by field_simp
    _ ≤ 1 / ε := one_div_le_one_div_of_le hε he

end LaguerreGeneral.Internal
