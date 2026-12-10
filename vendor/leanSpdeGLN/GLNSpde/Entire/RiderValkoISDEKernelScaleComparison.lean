import GLNSpde.Draft.Equilibrium
import ISDE.InverseBesselDilation
import CauchyMoments.RealBessel

/-! Comparison of the receiving inverse-Bessel expression and the two
reciprocal kernel scales, including their diagonal values. -/

noncomputable section

open Filter
open scoped Topology

namespace GLNSpde
open Draft

private theorem sqrt_eight_div_eq_besselArg (x : ℝ) :
    Real.sqrt (8 / x) = besselArg x := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8), besselArg]
  have h : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1
      norm_num
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [h4]
  rw [h]

private theorem differentiableAt_besselJ_comp (ν : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : 0 < f x) :
    DifferentiableAt ℝ (fun u => besselJ ν (f u)) x :=
  (CauchyMoments.hasDerivAt_realBesselJ ν (f x) hx).differentiableAt.comp x hf

private theorem besselNumerator_reciprocal_eight (ν x y : ℝ) :
    ISDE.besselNumerator ν (8 / x) (8 / y) =
      (2 * Real.sqrt 2) *
        ((besselJ (ν + 1) (besselArg x) / Real.sqrt x) * besselJ ν (besselArg y) -
          (besselJ (ν + 1) (besselArg y) / Real.sqrt y) * besselJ ν (besselArg x)) := by
  unfold ISDE.besselNumerator
  rw [sqrt_eight_div_eq_besselArg x, sqrt_eight_div_eq_besselArg y]
  change besselArg x * besselJ (ν + 1) (besselArg x) * besselJ ν (besselArg y) -
      besselArg y * besselJ (ν + 1) (besselArg y) * besselJ ν (besselArg x) = _
  simp only [besselArg]
  ring

/-- The receiving scale-eight expression is the native kernel at reciprocal
scale eight. The equality also carries the diagonal derivative convention. -/
theorem inverseBesselKernelFromISDE_eq_eight (ν : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    inverseBesselKernelFromISDE ν x y = ISDE.inverseBesselKernelAt 8 ν x y := by
  let U (z : ℝ) := besselJ (ν + 1) (besselArg z) / Real.sqrt z
  let V (z : ℝ) := besselJ ν (besselArg z)
  by_cases hxy : x = y
  · subst y
    let R (z : ℝ) := 8 / z
    let N (u : ℝ) := ISDE.besselNumerator ν u (R x)
    have hS : DifferentiableAt ℝ Real.sqrt x :=
      differentiableAt_id.sqrt hx.ne'
    have hArg : DifferentiableAt ℝ besselArg x :=
      (differentiableAt_const (2 * Real.sqrt 2)).div hS (Real.sqrt_pos.mpr hx).ne'
    have hArgPos : 0 < besselArg x := by
      unfold besselArg
      positivity
    have hU : DifferentiableAt ℝ U x :=
      (differentiableAt_besselJ_comp (ν + 1) hArg hArgPos).div hS (Real.sqrt_pos.mpr hx).ne'
    have hV : DifferentiableAt ℝ V x := differentiableAt_besselJ_comp ν hArg hArgPos
    have hRight :
        HasDerivAt (fun z => (2 * Real.sqrt 2) * (U z * V x - U x * V z))
          ((2 * Real.sqrt 2) * (deriv U x * V x - U x * deriv V x)) x :=
      ((hU.hasDerivAt.mul_const (V x)).sub (hV.hasDerivAt.const_mul (U x))).const_mul _
    have hRight' : HasDerivAt (N ∘ R)
        ((2 * Real.sqrt 2) * (deriv U x * V x - U x * deriv V x)) x :=
      hRight.congr_of_eventuallyEq (Eventually.of_forall fun z => besselNumerator_reciprocal_eight ν z x)
    have hRx : 0 < R x := by dsimp [R]; positivity
    have hRS : DifferentiableAt ℝ Real.sqrt (R x) :=
      differentiableAt_id.sqrt hRx.ne'
    have hJ (α : ℝ) : DifferentiableAt ℝ (fun u => besselJ α (Real.sqrt u)) (R x) :=
      differentiableAt_besselJ_comp α hRS (Real.sqrt_pos.mpr hRx)
    have hN : DifferentiableAt ℝ N (R x) := by
      change DifferentiableAt ℝ
        (fun u => Real.sqrt u * besselJ (ν + 1) (Real.sqrt u) * besselJ ν (Real.sqrt (R x)) -
          (Real.sqrt (R x) * besselJ (ν + 1) (Real.sqrt (R x))) * besselJ ν (Real.sqrt u)) (R x)
      exact (((hRS.mul (hJ (ν+1))).mul_const _).sub ((hJ ν).const_mul _))
    have hR : DifferentiableAt ℝ R x :=
      (differentiableAt_const (8 : ℝ)).div differentiableAt_id hx.ne'
    have hChain : deriv (N ∘ R) x = deriv N (R x) * (-8 / x ^ 2) := by
      simpa only [R, deriv_const_div_id] using deriv_comp x hN hR
    have hd := hRight'.deriv.symm.trans hChain
    change -Real.sqrt 2 * dividedWronskian U V x x = _
    rw [dividedWronskian, ite_eq_left rfl, ISDE.inverseBesselKernelAt,
      ISDE.besselKernel, ite_eq_left rfl]
    change -Real.sqrt 2 * (deriv U x * V x - U x * deriv V x) =
      8 / (x*x) * (deriv N (R x) / 2)
    calc
      _ = -((2 * Real.sqrt 2) * (deriv U x * V x - U x * deriv V x)) / 2 := by ring
      _ = _ := by rw [hd, pow_two]; ring
  · have hR : 8 / x - 8 / y = -(8 : ℝ) * (x-y) / (x*y) := by
      field_simp [hx.ne', hy.ne']
      ring
    have hRne : 8 / x ≠ 8 / y := by
      apply sub_ne_zero.mp
      rw [hR]
      exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hxy)) (mul_ne_zero hx.ne' hy.ne')
    change -Real.sqrt 2 * dividedWronskian U V x y = _
    rw [dividedWronskian, ite_eq_right hxy, ISDE.inverseBesselKernelAt,
      ISDE.besselKernel, ite_eq_right hRne, besselNumerator_reciprocal_eight, hR]
    change -Real.sqrt 2 * ((U x * V y - U y * V x) / (x-y)) =
      8 / (x*y) * ((2 * Real.sqrt 2) * (U x * V y - U y * V x) /
        (2 * (-(8 : ℝ) * (x-y) / (x*y))))
    field_simp [hx.ne', hy.ne', sub_ne_zero.mpr hxy]

/-- Dilating particles by two multiplies the two-variable kernel argument
scale by two and gives the reciprocal Lebesgue Jacobian. -/
theorem inverseBesselKernelFromISDE_eq_dilate_native (ν : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    inverseBesselKernelFromISDE ν x y =
      (1 / 2) * ISDE.inverseBesselKernel ν (x / 2) (y / 2) := by
  rw [inverseBesselKernelFromISDE_eq_eight ν hx hy]
  have h := ISDE.inverseBesselKernelAt_mul 4 ν 2 (x/2) (y/2) (by norm_num)
  rw [show (2 : ℝ) * 4 = 8 by norm_num, show (2 : ℝ) * (x/2) = x by ring,
    show (2 : ℝ) * (y/2) = y by ring] at h
  simpa only [one_div, ISDE.inverseBesselKernelAt, ISDE.inverseBesselKernel] using h

end GLNSpde
