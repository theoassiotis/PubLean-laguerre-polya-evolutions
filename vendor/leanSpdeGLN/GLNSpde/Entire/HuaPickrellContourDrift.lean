import GLNSpde.Entire.HuaPickrellLogAnalyticPath
import GLNSpde.Entire.HuaPickrellRegularPart

/-! The deterministic contour drift and reciprocal change of variables
in (69)–(70). The bracket term is made explicit in the change of variables. -/

noncomputable section
open Complex Metric Set
open scoped Topology

namespace GLNSpde
open Draft

/-- One fixed circle and one marked simple root give the contour drift of
the zero in the logarithmic equation (68). -/
theorem circleIntegral_hpLogarithmicDriftDerivative_of_simpleRoot
    (s : ℂ) (f : Entire) {u c : ℂ} {r : ℝ}
    (hu : u ∈ ball c r) (hU : f.val u = 0) (hSimple : deriv f.val u ≠ 0)
    (hNo : ∀ z ∈ closedBall c r, z ≠ u → f.val z ≠ 0) :
    (∮ z in C(c,r), z * deriv (hpLogarithmicDrift s f) z) =
      (2 * (Real.pi : ℂ) * I) * (2 * ((s.re : ℂ) + 1) * u +
        2 * u^2 * logDeriv (dslope f.val u) u) := by
  let U := {z : ℂ | f.val z ≠ 0}
  let ψ := logDeriv f.val
  let A := fun z : ℂ => 2 * (s.im : ℂ) * z + z^2
  let B := fun z : ℂ => z * ψ z
  let D := fun z : ℂ => z^2 * (ψ z)^2
  let a : ℂ := 2 * (s.re : ℂ)
  have hR : 0 ≤ r := (lt_of_le_of_lt dist_nonneg (mem_ball.mp hu)).le
  have hOpen : IsOpen U := isOpen_ne_fun f.val.continuous continuous_const
  have hSphere : sphere c r ⊆ U := by
    intro z hz
    have hne : z ≠ u := by
      rintro rfl
      exact (mem_ball.mp hu).ne (mem_sphere.mp hz)
    exact hNo z (sphere_subset_closedBall hz) hne
  have hA : Differentiable ℂ A := by dsimp [A]; fun_prop
  have hψ : DifferentiableOn ℂ ψ U := by
    change DifferentiableOn ℂ (fun z => deriv f.val z / f.val z) U
    exact (differentiable_deriv_entire f).differentiableOn.div f.property.differentiableOn
      (fun _ hz => hz)
  have hB : DifferentiableOn ℂ B U := differentiableOn_id.mul hψ
  have hD : DifferentiableOn ℂ D U := (differentiableOn_id.pow 2).mul (hψ.pow 2)
  have he : hpLogarithmicDrift s f = fun z => -(A z + a * B z + D z) := by
    funext z
    simp only [hpLogarithmicDrift, glLogarithmicDrift, entireLogDerivative,
      A, B, D, a, ψ, logDeriv_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  have hDiff : DifferentiableOn ℂ (hpLogarithmicDrift s f) U := by
    rw [he]
    exact ((hA.differentiableOn.add (hB.const_mul a)).add hD).neg
  have hIntA : CircleIntegrable A c r := hA.continuous.continuousOn.circleIntegrable hR
  have hIntB : CircleIntegrable (fun z => a * B z) c r :=
    ((hB.const_mul a).continuousOn.mono hSphere).circleIntegrable hR
  have hIntD : CircleIntegrable D c r := (hD.continuousOn.mono hSphere).circleIntegrable hR
  have hZero : (∮ z in C(c,r), A z) = 0 :=
    (hA.differentiableOn.diffContOnCl : DiffContOnCl ℂ A (ball c r)).circleIntegral_eq_zero hR
  have hNeg : (∮ z in C(c,r), -(A z + a * B z + D z)) =
      -(∮ z in C(c,r), A z + a * B z + D z) := by
    simpa only [neg_one_mul] using circleIntegral.integral_const_mul (-1 : ℂ)
      (fun z => A z + a * B z + D z) c r
  have hAddD : (∮ z in C(c,r), A z + a * B z + D z) =
      (∮ z in C(c,r), A z + a * B z) + (∮ z in C(c,r), D z) := by
    simpa only [Pi.add_apply] using circleIntegral.integral_add (hIntA.add hIntB) hIntD
  have hAddB : (∮ z in C(c,r), A z + a * B z) =
      (∮ z in C(c,r), A z) + (∮ z in C(c,r), a * B z) :=
    circleIntegral.integral_add hIntA hIntB
  rw [circleIntegral_mul_deriv_eq_neg_of_differentiableOn_open hR hOpen hSphere hDiff, he, hNeg, neg_neg]
  rw [hAddD, hAddB, hZero, zero_add, circleIntegral.integral_const_mul]
  change a * (∮ z in C(c,r), z * logDeriv f.val z) +
    (∮ z in C(c,r), z^2 * (logDeriv f.val z)^2) = _
  rw [circleIntegral_mul_logDeriv_of_simpleRoot f hu hU hSimple hNo,
    circleIntegral_sq_mul_logDeriv_sq_of_simpleRoot f hu hU hSimple hNo]
  unfold a
  ring

/-- The deterministic drift in (70), after applying the reciprocal Itô
change of variable with extracted zero bracket density `2 u²`. -/
theorem huaPickrell_reciprocalDrift_eq_contour (s : ℂ) (f : LP (1/2)) (i : ZeroIndex)
    {c : ℂ} {r : ℝ} (hi : signedParticle (signedCanonicalHomeomorph.symm f) i ≠ 0)
    (hu : ((signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ)⁻¹) ∈ ball c r)
    (hU : f.val.val ((signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ)⁻¹) = 0)
    (hSimple : deriv f.val.val ((signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ)⁻¹) ≠ 0)
    (hNo : ∀ z ∈ closedBall c r,
      z ≠ ((signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ)⁻¹) → f.val.val z ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v;
    -(a i : ℂ)^2 * ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c,r), z * deriv (hpLogarithmicDrift s f.val) z)) + 2 * (a i : ℂ) =
      ((hpReciprocalDrift s a (gammaHP f.val) i +
        2 * (v.val.2.2.2 - sumSquares v.val) / a i : ℝ) : ℂ) := by
  dsimp only
  rw [circleIntegral_hpLogarithmicDriftDerivative_of_simpleRoot s f.val hu hU hSimple hNo,
    inv_mul_cancel_left₀, huaPickrell_regularLogDerivative_of_simpleParticle f i hi hSimple]
  · unfold hpReciprocalDrift
    push_cast
    have h : (signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ) ≠ 0 := by exact_mod_cast hi
    field_simp [h]
    ring
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

end GLNSpde
