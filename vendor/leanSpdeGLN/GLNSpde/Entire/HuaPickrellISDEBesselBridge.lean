import GLNSpde.Draft.Equilibrium
import ISDE.HuaPickrellBesselAnalysis




noncomputable section

open Filter
open scoped Topology

namespace GLNSpde
open Draft

private theorem twice_huaPickrellConstant (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    2 * huaPickrellConstant s = 1 / 2 := by
  have hTwo : (0 : ℝ) < 2 := by norm_num
  have h₁ : (2 : ℝ) ^ (2 * s - 1 / 2) * (2 : ℝ) ^ (2 * s + 1 / 2) =
      (2 : ℝ) ^ (4 * s) := by
    rw [← Real.rpow_add hTwo, show 2 * s - 1 / 2 + (2 * s + 1 / 2) = 4 * s by ring]
  have h₂ : (2 : ℝ) ^ (4 * s) = 2 * (2 : ℝ) ^ (4 * s - 1) := by
    calc
      (2 : ℝ) ^ (4 * s) = (2 : ℝ) ^ ((1 : ℝ) + (4 * s - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hTwo, Real.rpow_one]
  calc
    _ = ISDE.huaPickrellBesselCoefficient s *
        ((2 : ℝ) ^ (2 * s - 1 / 2) * Real.Gamma (s + 1 / 2)) *
        ((2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)) := by
      calc
        _ = (2 * (2 : ℝ) ^ (4 * s - 1)) *
            (Real.Gamma (s + 1) ^ 2 * Real.Gamma (s + 1 / 2) * Real.Gamma (s + 3 / 2) /
            (Real.pi * (Real.Gamma (2 * s + 1) * Real.Gamma (2 * s + 2)))) := by
          unfold huaPickrellConstant
          rw [show Real.rpow 2 (4 * s - 1) = (2 : ℝ) ^ (4 * s - 1) from rfl]
          ring
        _ = _ := by
          rw [← h₂, ← h₁]
          unfold ISDE.huaPickrellBesselCoefficient
          ring
    _ = _ := ISDE.huaPickrellBesselCoefficient_mul_factors s hs

private theorem differentiableAt_bessel_inverse_abs (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun z => besselJ a (1 / |z|)) x := by
  have hInv : DifferentiableAt ℝ (fun z : ℝ => 1 / |z|) x :=
    DifferentiableAt.div (differentiableAt_const (1 : ℝ))
      (differentiableAt_abs hx) (abs_ne_zero.mpr hx)
  have hB := (CauchyMoments.hasDerivAt_realBesselJ a _ (one_div_pos.mpr (abs_pos.mpr hx))).differentiableAt
  change DifferentiableAt ℝ (CauchyMoments.realBesselJ a ∘ fun z => 1 / |z|) x
  exact hB.comp x hInv

private theorem dividedWronskian_shared_weight (a u v : ℝ → ℝ) (x y : ℝ)
    (ha : DifferentiableAt ℝ a x) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dividedWronskian (fun z => a z * u z) (fun z => a z * v z) x y =
      a x * a y * dividedWronskian u v x y := by
  by_cases h : x = y
  · subst y
    simp [dividedWronskian, deriv_fun_mul ha hu, deriv_fun_mul ha hv]
    ring
  · simp only [dividedWronskian, ite_eq_right h, div_eq_mul_inv]
    ring

/-- The receiving Bessel expression matches the exact imported signed kernel,
including the diagonal derivative value at every nonzero coordinate. -/
theorem huaPickrellKernelFromOrbital_eq_isde (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    huaPickrellKernelFromOrbital s x y = ISDE.huaPickrellBesselKernel s x y := by
  let a (z : ℝ) := 1 / Real.sqrt |z|
  let u := huaPickrellEven s
  let v (z : ℝ) := if 0 < z then huaPickrellOddFactor s z else -huaPickrellOddFactor s z
  let w (z : ℝ) := Real.sign z / Real.sqrt |z| * CauchyMoments.realBesselJ (s + 1 / 2) (1 / |z|)
  have ha : DifferentiableAt ℝ a x := by
    have hSqrt : DifferentiableAt ℝ (fun z : ℝ => Real.sqrt |z|) x :=
      (differentiableAt_abs hx).sqrt (abs_ne_zero.mpr hx)
    exact DifferentiableAt.div (differentiableAt_const (1 : ℝ)) hSqrt
      (Real.sqrt_pos.mpr (abs_pos.mpr hx)).ne'
  have hu : DifferentiableAt ℝ u x := differentiableAt_bessel_inverse_abs _ hx
  have hv : DifferentiableAt ℝ v x := by
    have hB : DifferentiableAt ℝ (huaPickrellOddFactor s) x := differentiableAt_bessel_inverse_abs _ hx
    rcases lt_or_gt_of_ne hx with hx₀ | hx₀
    · apply hB.neg.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hx₀] with z hz
      exact ite_eq_right (not_lt.mpr hz.le)
    · apply hB.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hx₀] with z hz
      exact ite_eq_left hz
  have hw (z : ℝ) (hz : z ≠ 0) : w z = a z * v z := by
    rcases lt_or_gt_of_ne hz with hz₀ | hz₀
    · simp only [w, a, v, huaPickrellOddFactor, besselJ, CauchyMoments.realBesselJ,
        Real.sign_of_neg hz₀, ite_eq_right (not_lt.mpr hz₀.le)]
      ring
    · simp only [w, a, v, huaPickrellOddFactor, besselJ, CauchyMoments.realBesselJ,
        Real.sign_of_pos hz₀, ite_eq_left hz₀]
  have hw' : w =ᶠ[𝓝 x] fun z => a z * v z := by
    filter_upwards [isOpen_ne.mem_nhds (show x ∈ {z : ℝ | z ≠ 0} from hx)] with z hz
    exact hw z hz
  have hW : dividedWronskian (fun z => a z * u z) w x y =
      dividedWronskian (fun z => a z * u z) (fun z => a z * v z) x y := by
    by_cases h : x = y
    · subst y
      simp only [dividedWronskian, hw x hx, hw'.deriv_eq]
    · simp only [dividedWronskian, ite_eq_right h, hw x hx, hw y hy]
  rw [ISDE.huaPickrellBesselKernel_eq_qiu s x y hs]
  change 2 * huaPickrellConstant s / (Real.sqrt |x| * Real.sqrt |y|) *
    dividedWronskian u v x y = (1 / 2) * dividedWronskian (fun z => a z * u z) w x y
  rw [twice_huaPickrellConstant s hs, hW, dividedWronskian_shared_weight a u v x y ha hu hv]
  dsimp only [a]
  ring

end GLNSpde
