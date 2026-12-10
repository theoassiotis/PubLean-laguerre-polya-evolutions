import GLNSpde.Draft.States
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RemovableSingularity

/-! On a fixed contour surrounding exactly one simple zero, its
logarithmic derivative has the checked residue needed in Proposition 1.8. -/

noncomputable section

open Set Filter MeasureTheory Complex Metric
open scoped Topology

namespace GLNSpde
open Draft

/-- The entire factor obtained by removing the linear zero at `u`. -/
private theorem differentiable_dslope_entire (f : Entire) (u : ℂ) :
    Differentiable ℂ (dslope f.1 u) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr f.2.differentiableOn

private theorem logDeriv_eq_inv_add_dslope (f : Entire) (u : ℂ) (hU : f.1 u = 0)
    {z : ℂ} (hz : z ≠ u) (hg : dslope f.1 u z ≠ 0) :
    logDeriv f.1 z = (z - u)⁻¹ + logDeriv (dslope f.1 u) z := by
  let g := dslope f.1 u
  have hEq : (f.1 : ℂ → ℂ) = (fun w => w - u) * g := by
    funext w
    change f.1 w = (w-u) • dslope f.1 u w
    rw [sub_smul_dslope, hU, sub_zero]
  calc
    logDeriv f.1 z = logDeriv ((fun w => w - u) * g) z :=
      congrArg (fun h : ℂ → ℂ => logDeriv h z) hEq
    _ = _ := by
      rw [logDeriv_mul (f := fun w => w - u) (g := g) z (sub_ne_zero.mpr hz) hg
        (differentiableAt_id.sub_const u) ((differentiable_dslope_entire f u) z)]
      simp [logDeriv_apply, one_div, g]

private theorem dslope_ne_zero_on_closedBall_of_simpleRoot (f : Entire) {u c : ℂ} {r : ℝ}
    (hU : f.1 u = 0) (hSimple : deriv f.1 u ≠ 0)
    (hNo : ∀ z ∈ closedBall c r, z ≠ u → f.1 z ≠ 0) :
    ∀ z ∈ closedBall c r, dslope f.1 u z ≠ 0 := by
  intro z hz
  rcases eq_or_ne z u with rfl | hne
  · rwa [dslope_same]
  · intro h
    apply hNo z hz hne
    have he := sub_smul_dslope (f.1 : ℂ → ℂ) u z
    rwa [h, smul_zero, hU, sub_zero, eq_comm] at he

/-- The normalized integral of `z f'(z)/f(z)` is the unique root inside
the contour. The circle center and root may differ. -/
theorem circleIntegral_mul_logDeriv_of_simpleRoot (f : Entire) {u c : ℂ} {r : ℝ}
    (hu : u ∈ ball c r) (hU : f.1 u = 0) (hSimple : deriv f.1 u ≠ 0)
    (hNo : ∀ z ∈ closedBall c r, z ≠ u → f.1 z ≠ 0) :
    (∮ z in C(c, r), z * logDeriv f.1 z) = (2 * (Real.pi : ℂ) * I) * u := by
  let ρ := logDeriv (dslope f.1 u)
  let A (z : ℂ) := (z - u)⁻¹ • z
  let B (z : ℂ) := z * ρ z
  have hR : 0 ≤ r := (lt_of_le_of_lt dist_nonneg (mem_ball.mp hu)).le
  have hNon := dslope_ne_zero_on_closedBall_of_simpleRoot f hU hSimple hNo
  have hρ : DifferentiableOn ℂ ρ (closedBall c r) :=
    (differentiable_dslope_entire f u).deriv.differentiableOn.div
      (differentiable_dslope_entire f u).differentiableOn hNon
  have hB : DifferentiableOn ℂ B (closedBall c r) :=
    differentiableOn_id.mul hρ
  have hNe (z : ℂ) (hz : z ∈ sphere c r) : z ≠ u := by
    rintro rfl
    exact (mem_ball.mp hu).ne (mem_sphere.mp hz)
  have hA : CircleIntegrable A c r :=
    (((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun z hz => sub_ne_zero.mpr (hNe z hz))).smul
        continuous_id.continuousOn).circleIntegrable hR
  have hBi : CircleIntegrable B c r :=
    (hB.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR
  have hEq : EqOn (fun z => z * logDeriv f.1 z) (A + B) (sphere c r) := by
    intro z hz
    have h := logDeriv_eq_inv_add_dslope f u hU (hNe z hz)
      (hNon z (sphere_subset_closedBall hz))
    dsimp [A, B, ρ]
    rw [h]
    ring
  rw [circleIntegral.integral_congr hR hEq]
  simp only [Pi.add_apply]
  rw [circleIntegral.integral_add hA hBi]
  have hIntA : circleIntegral A c r = (2 * (Real.pi : ℂ) * I) * u := by
    exact DifferentiableOn.circleIntegral_sub_inv_smul
      (show DifferentiableOn ℂ id (closedBall c r) from differentiableOn_id) hu
  rw [hIntA, (hB.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR, add_zero]

private theorem circleIntegral_sub_zpow_neg_two_smul_of_differentiableOn
    {F : ℂ → ℂ} {u c : ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F (closedBall c r))
    (hu : u ∈ ball c r) :
    (∮ z in C(c, r), (z - u)^(-2 : ℤ) • F z) =
      (2 * (Real.pi : ℂ) * I) * deriv F u := by
  have hR : 0 ≤ r := (lt_of_le_of_lt dist_nonneg (mem_ball.mp hu)).le
  have hSphere : u ∉ sphere c |r| := by
    rw [abs_of_nonneg hR]
    intro hh
    exact (mem_ball.mp hu).ne (mem_sphere.mp hh)
  have hFI : CircleIntegrable F c r :=
    (hF.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR
  have h₁ := (hasDerivAt_circleIntegral_sub_inv_smul hFI hSphere).deriv
  have hEq : (fun w => ∮ z in C(c, r), (z - w)⁻¹ • F z) =ᶠ[𝓝 u]
      fun w => (2 * (Real.pi : ℂ) * I) * F w := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    exact hF.circleIntegral_sub_inv_smul hw
  have h₂ := ((hF.differentiableAt
    (mem_of_superset (isOpen_ball.mem_nhds hu) ball_subset_closedBall)).hasDerivAt.const_mul
      (2 * (Real.pi : ℂ) * I)).deriv
  exact h₁.symm.trans (hEq.deriv_eq.trans h₂)

/-- The quadratic logarithmic-derivative residue around a simple zero.
The regular part is the logarithmic derivative of the linear-factor quotient. -/
theorem circleIntegral_sq_mul_logDeriv_sq_of_simpleRoot (f : Entire) {u c : ℂ} {r : ℝ}
    (hu : u ∈ ball c r) (hU : f.1 u = 0) (hSimple : deriv f.1 u ≠ 0)
    (hNo : ∀ z ∈ closedBall c r, z ≠ u → f.1 z ≠ 0) :
    (∮ z in C(c, r), z^2 * (logDeriv f.1 z)^2) =
      (2 * (Real.pi : ℂ) * I) * (2 * u + 2 * u^2 * logDeriv (dslope f.1 u) u) := by
  let ρ := logDeriv (dslope f.1 u)
  let A (z : ℂ) := (z-u)^(-2 : ℤ) • z^2
  let B (z : ℂ) := (z-u)⁻¹ • (2 * z^2 * ρ z)
  let C (z : ℂ) := z^2 * (ρ z)^2
  have hR : 0 ≤ r := (lt_of_le_of_lt dist_nonneg (mem_ball.mp hu)).le
  have hNon := dslope_ne_zero_on_closedBall_of_simpleRoot f hU hSimple hNo
  have hρ : DifferentiableOn ℂ ρ (closedBall c r) :=
    (differentiable_dslope_entire f u).deriv.differentiableOn.div
      (differentiable_dslope_entire f u).differentiableOn hNon
  have hZ : DifferentiableOn ℂ (fun z : ℂ => z^2) (closedBall c r) :=
    differentiableOn_id.pow 2
  have hBd : DifferentiableOn ℂ (fun z : ℂ => 2 * z^2 * ρ z) (closedBall c r) :=
    (((differentiable_const (2 : ℂ)).differentiableOn).mul hZ).mul hρ
  have hCd : DifferentiableOn ℂ C (closedBall c r) := hZ.mul (hρ.pow 2)
  have hNe (z : ℂ) (hz : z ∈ sphere c r) : z ≠ u := by
    rintro rfl
    exact (mem_ball.mp hu).ne (mem_sphere.mp hz)
  have hInv : ContinuousOn (fun z : ℂ => (z-u)⁻¹) (sphere c r) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀
      (fun z hz => sub_ne_zero.mpr (hNe z hz))
  have hA : CircleIntegrable A c r := by
    have h := ((hInv.pow 2).smul
      (hZ.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hR
    have he : A = ((fun z : ℂ => (z-u)⁻¹)^2) • (fun z : ℂ => z^2) := by
      funext z
      change (z-u)^(-2 : ℤ) • z^2 = ((z-u)⁻¹)^2 • z^2
      rw [zpow_neg, zpow_ofNat, inv_pow]
    rwa [he]
  have hB : CircleIntegrable B c r :=
    (hInv.smul (hBd.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hR
  have hC : CircleIntegrable C c r :=
    (hCd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR
  have hEq : EqOn (fun z => z^2 * (logDeriv f.1 z)^2)
      (fun z => A z + B z + C z) (sphere c r) := by
    intro z hz
    have h := logDeriv_eq_inv_add_dslope f u hU (hNe z hz)
      (hNon z (sphere_subset_closedBall hz))
    simp only [A, B, C, ρ, h, zpow_neg, zpow_ofNat, ← inv_pow, smul_eq_mul]
    ring
  rw [circleIntegral.integral_congr hR hEq]
  change (∮ z in C(c, r), (A + B) z + C z) = _
  rw [circleIntegral.integral_add (hA.add hB) hC]
  simp only [Pi.add_apply]
  rw [circleIntegral.integral_add hA hB]
  have hIntA : circleIntegral A c r = (2 * (Real.pi : ℂ) * I) * (2 * u) := by
    rw [show A = fun z => (z-u)^(-2 : ℤ) • z^2 from rfl,
      circleIntegral_sub_zpow_neg_two_smul_of_differentiableOn hZ hu]
    congr 1
    simp
  have hIntB : circleIntegral B c r = (2 * (Real.pi : ℂ) * I) * (2 * u^2 * ρ u) :=
    hBd.circleIntegral_sub_inv_smul hu
  rw [hIntA, hIntB, (hCd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR]
  dsimp only [ρ]
  ring

private theorem circleIntegral_deriv_zero_of_differentiableOn_open
    {F : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hU : IsOpen U)
    (hs : sphere c r ⊆ U) (hF : DifferentiableOn ℂ F U) :
    (∮ z in C(c, r), deriv F z) = 0 := by
  have hI : CircleIntegrable (deriv F) c r :=
    ((hF.deriv hU).continuousOn.mono hs).circleIntegrable hr
  have hChain (θ : ℝ) :
      HasDerivAt (F ∘ circleMap c r)
        (deriv (circleMap c r) θ • deriv F (circleMap c r θ)) θ := by
    have hθ : circleMap c r θ ∈ sphere c r := by
      have h := mem_range_self (f := circleMap c r) θ
      rwa [range_circleMap, abs_of_nonneg hr] at h
    exact ((hF.differentiableAt (hU.mem_nhds (hs hθ))).hasDerivAt).scomp θ
      ((differentiable_circleMap c r θ).hasDerivAt)
  have hEnd : circleMap c r (2 * Real.pi) = circleMap c r 0 := by
    simpa only [zero_add] using (periodic_circleMap c r) 0
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hChain θ) hI.out]
  simp only [Function.comp_apply, hEnd, sub_self]

/-- Integration by parts for functions holomorphic along the contour.
The function can have poles inside the disc. -/
theorem circleIntegral_mul_deriv_eq_neg_of_differentiableOn_open
    {F : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hU : IsOpen U)
    (hs : sphere c r ⊆ U) (hF : DifferentiableOn ℂ F U) :
    (∮ z in C(c, r), z * deriv F z) = -(∮ z in C(c, r), F z) := by
  let G (z : ℂ) := z * F z
  have hG : DifferentiableOn ℂ G U := differentiableOn_id.mul hF
  have hh : EqOn (deriv G) (fun z => z * deriv F z + F z) (sphere c r) := by
    intro z hz
    have hFz := hF.differentiableAt (hU.mem_nhds (hs hz))
    change deriv (fun w => id w * F w) z = _
    rw [deriv_fun_mul differentiableAt_id hFz]
    simp [id, add_comm]
  have hI : CircleIntegrable F c r := (hF.continuousOn.mono hs).circleIntegrable hr
  have hJ : CircleIntegrable (fun z => z * deriv F z) c r :=
    (continuous_id.continuousOn.mul ((hF.deriv hU).continuousOn.mono hs)).circleIntegrable hr
  have hZero := circleIntegral_deriv_zero_of_differentiableOn_open hr hU hs hG
  rw [circleIntegral.integral_congr hr hh, circleIntegral.integral_add hJ hI] at hZero
  exact add_eq_zero_iff_eq_neg.mp hZero

end GLNSpde
