import ISDE.Finite.GeneratorVandermonde
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The scalar differential expression preceding (103), the eigenvalue
difference, and the integration in (104) of arXiv:2408.00717v2, §3.2. -/

open MeasureTheory Set
open scoped ContDiff Topology

namespace ISDE.Finite

private theorem hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ 3 f x) (hm : (m : ℕ∞ω) < 3) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  have hWithin : ContDiffWithinAt ℝ 3 f univ x := hf
  have h := hWithin.differentiableWithinAt_iteratedDerivWithin hm (by simp [uniqueDiffOn_univ])
  rw [iteratedDerivWithin_univ, differentiableWithinAt_univ] at h
  simpa only [← iteratedDeriv_succ] using h.hasDerivAt

/-- The scalar differential relation used to differentiate the upper backward
equation, with three derivatives locally at the starting point. -/
theorem deriv_scalarGenerator_succ_of_contDiffAt (η : ℝ) (N : ℕ) {f : ℝ → ℝ}
    (x : ℝ) (hf : ContDiffAt ℝ 3 f x) :
    deriv (scalarGenerator η (N + 1) f) x =
      scalarGenerator η N (deriv f) x + (-η / 2 - (N : ℝ)) * deriv f x := by
  have hfirst : HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hf (by exact_mod_cast (show 1 < (3 : ℕ) by decide))
  have hsecond : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hf (by exact_mod_cast (show 2 < (3 : ℕ) by decide))
  have hdiffusion : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (2 * x / 2) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> simp
  have hdrift : HasDerivAt (fun y : ℝ => (1 - η / 2 - ((N + 1 : ℕ) : ℝ)) * y + 1 / 2)
      (1 - η / 2 - ((N + 1 : ℕ) : ℝ)) x := by
    simpa using (((hasDerivAt_id x).const_mul
      (1 - η / 2 - ((N + 1 : ℕ) : ℝ))).add_const (1 / 2))
  have h := ((hdiffusion.mul hsecond).add (hdrift.mul hfirst)).deriv
  change deriv (scalarGenerator η (N + 1) f) x = _ at h
  rw [h, scalarGenerator,
    show iteratedDeriv 2 (deriv f) = iteratedDeriv 3 f from iteratedDeriv_succ'.symm,
    show iteratedDeriv 1 (deriv f) = iteratedDeriv 2 f from iteratedDeriv_succ'.symm,
    ← iteratedDeriv_one (f := f)]
  push_cast
  ring

/-- The scalar differential relation on smooth real functions. -/
theorem deriv_scalarGenerator_succ (η : ℝ) (N : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (scalarGenerator η (N + 1) f) x =
      scalarGenerator η N (deriv f) x + (-η / 2 - (N : ℝ)) * deriv f x :=
  deriv_scalarGenerator_succ_of_contDiffAt η N x <|
    hf.contDiffAt.of_le (le_of_lt (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 3)))

/-- The differential relation implies that the exponentially rescaled spatial
derivative solves the lower backward equation at the point under consideration.
The upper backward equation is assumed locally in the space variable. -/
theorem hasDerivAt_lowerBackwardCandidate (η : ℝ) (N : ℕ) (t x : ℝ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffAt ℝ 3 (u t) x)
    (hmixed : HasDerivAt (fun s => deriv (u s) x)
      (deriv (fun y => deriv (fun s => u s y) t) x) t)
    (hbackward : (fun y => deriv (fun s => u s y) t) =ᶠ[𝓝 x] scalarGenerator η (N + 1) (u t)) :
    HasDerivAt (fun s => Real.exp ((η / 2 + (N : ℝ)) * s) * deriv (u s) x)
      (scalarGenerator η N (fun y => Real.exp ((η / 2 + (N : ℝ)) * t) * deriv (u t) y) x) t := by
  have hExp := ((hasDerivAt_id t).const_mul (η / 2 + (N : ℝ))).exp
  refine (hExp.mul hmixed).congr_deriv ?_
  rw [hbackward.deriv_eq, deriv_scalarGenerator_succ_of_contDiffAt η N x hu]
  simp only [scalarGenerator, iteratedDeriv_const_mul_field, id_eq, mul_one]
  ring

/-- The generator eigenvalue difference used after the column operations in §3.2. -/
theorem vandermondeEigenvalue_succ_sub (η : ℝ) (N : ℕ) :
    vandermondeEigenvalue η (N + 1) - vandermondeEigenvalue η N =
      (N : ℝ) * (-η / 2 - (N : ℝ)) := by
  unfold vandermondeEigenvalue
  push_cast
  ring

/-- Equation (104) from the upper-tail derivative in (103). The starting point may
be zero. The tail only needs to be continuous at the ends of the interval. -/
theorem neg_integral_scalarDensity_eq_tail_sub (η : ℝ) (N : ℕ) (t z x : ℝ)
    (hx : 0 ≤ x) {pLower : ℝ → ℝ} {pUpper : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun a => ∫ y in Ioi z, pUpper a y) (Icc 0 x))
    (hderiv : ∀ a ∈ Ioo 0 x, HasDerivAt (fun b => ∫ y in Ioi z, pUpper b y)
      (Real.exp ((-η / 2 - (N : ℝ)) * t) * pLower a) a)
    (hint : IntervalIntegrable pLower volume 0 x) :
    -(∫ y in 0..x, pLower y) =
      Real.exp ((η / 2 + (N : ℝ)) * t) *
        ((∫ y in Ioi z, pUpper 0 y) - ∫ y in Ioi z, pUpper x y) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv
    (hint.const_mul (Real.exp ((-η / 2 - (N : ℝ)) * t)))
  rw [intervalIntegral.integral_const_mul] at h
  rw [← neg_sub, ← h]
  have hexp : Real.exp ((η / 2 + (N : ℝ)) * t) * Real.exp ((-η / 2 - (N : ℝ)) * t) = 1 := by
    rw [← Real.exp_add, show (η / 2 + (N : ℝ)) * t + (-η / 2 - (N : ℝ)) * t = 0 by ring,
      Real.exp_zero]
  rw [mul_neg, ← mul_assoc, hexp, one_mul]

end ISDE.Finite
