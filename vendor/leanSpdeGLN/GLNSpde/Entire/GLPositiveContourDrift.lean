import GLNSpde.Entire.GLPositiveContourRoots
import GLNSpde.Entire.GLLogarithmicAnalyticPath

/-! Deterministic residue computations for the drift of the reciprocal
zero in (59), and the inverse Itô drift in (60). -/

noncomputable section

open Complex Metric Set
open scoped Topology

namespace GLNSpde
open Draft

/-- Weighting the derivative of the Burgers drift by `z` and integrating
around one simple zero gives the drift in equation (59). -/
theorem circleIntegral_glLogarithmicDriftDerivative_of_simpleRoot
    (θ : ℝ) (f : Entire) {u c : ℂ} {r : ℝ}
    (hu : u ∈ ball c r) (hU : f.val u = 0) (hSimple : deriv f.val u ≠ 0)
    (hNo : ∀ z ∈ closedBall c r, z ≠ u → f.val z ≠ 0) :
    (∮ z in C(c,r), z * deriv (glLogarithmicDrift θ f) z) =
      (2 * (Real.pi : ℂ) * I) * ((1 - (θ : ℂ) / 2) * u + u^2 * logDeriv (dslope f.val u) u) := by
  let U := {z : ℂ | f.val z ≠ 0}
  let ψ := logDeriv f.val
  let A (z : ℂ) := z * ψ z
  let B (z : ℂ) := z^2 * (ψ z)^2
  let a : ℂ := (θ : ℂ) / 2
  let b : ℂ := -(1/2)
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hu)).le
  have hOpen : IsOpen U := isOpen_ne_fun f.val.continuous continuous_const
  have hSphere : sphere c r ⊆ U := by
    intro z hz
    apply hNo z (sphere_subset_closedBall hz)
    rintro rfl
    exact (mem_ball.mp hu).ne (mem_sphere.mp hz)
  have hψ : DifferentiableOn ℂ ψ U := by
    change DifferentiableOn ℂ (fun z => deriv f.val z / f.val z) U
    exact (differentiable_deriv_entire f).differentiableOn.div f.property.differentiableOn (fun _ hz => hz)
  have hA : DifferentiableOn ℂ A U := differentiableOn_id.mul hψ
  have hB : DifferentiableOn ℂ B U := (differentiableOn_id.pow 2).mul (hψ.pow 2)
  have hD : DifferentiableOn ℂ (glLogarithmicDrift θ f) U := fun z hz =>
    (differentiableAt_glLogarithmicDrift θ f z hz).differentiableWithinAt
  have hEq : glLogarithmicDrift θ f = fun z => a * A z + b * B z := by
    funext z
    simp only [glLogarithmicDrift, entireLogDerivative, logDeriv_apply, A, B, a, b, ψ]
    ring
  have hIntA := ((hA.const_mul a).continuousOn.mono hSphere).circleIntegrable hr
  have hIntB := ((hB.const_mul b).continuousOn.mono hSphere).circleIntegrable hr
  rw [circleIntegral_mul_deriv_eq_neg_of_differentiableOn_open hr hOpen hSphere hD, hEq,
    circleIntegral.integral_add hIntA hIntB, circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  change -(a * (∮ z in C(c,r), z * logDeriv f.val z) +
      b * (∮ z in C(c,r), z^2 * (logDeriv f.val z)^2)) = _
  rw [circleIntegral_mul_logDeriv_of_simpleRoot f hu hU hSimple hNo,
    circleIntegral_sq_mul_logDeriv_sq_of_simpleRoot f hu hU hSimple hNo]
  dsimp only [a, b]
  ring

/-- The pre-excess drift of the positive reciprocal-zero coordinate in
(59). Removing the zero leaves minus the enhanced interaction. -/
def glContourZeroDrift (θ : ℝ) (v : UpsilonPlus) (i : ℕ) : ℝ :=
  (1 - θ / 2) * glReciprocalZero v i -
    (glReciprocalZero v i)^2 * ISDE.enhancedInteraction (positiveISDEOmega v) i

private theorem reciprocalGapInv_eq_neg_interaction (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i j : ℕ) :
    (if j = i then 0 else (glReciprocalZero v i - glReciprocalZero v j)⁻¹) =
      -ISDE.interaction v.val.1 i j := by
  by_cases hj : j = i
  · simp [ISDE.interaction, hj]
  · let a := v.val.1 i
    let b := v.val.1 j
    have ha : a ≠ 0 := (hv.2 i).ne'
    have hb : b ≠ 0 := (hv.2 j).ne'
    simp only [ISDE.interaction, ite_eq_right hj, glReciprocalZero]
    change (a⁻¹ - b⁻¹)⁻¹ = -(a*b/(a-b))
    have h : a⁻¹ - b⁻¹ = (b-a)/(a*b) := by
      field_simp [ha,hb]
    rw [h, inv_div, show b-a = -(a-b) by ring, div_neg_eq_neg_div]

/-- Absolute summability in the reciprocal interaction of (59). -/
theorem summable_glReciprocalZeroGapInv (v : UpsilonPlus) (hv : strictPositive v.val.1) (i : ℕ) :
    Summable (fun j => if j = i then 0 else (glReciprocalZero v i - glReciprocalZero v j)⁻¹) := by
  simp_rw [reciprocalGapInv_eq_neg_interaction v hv i]
  exact (ISDE.summable_interaction_of_positive (positiveISDEOmega v) i (hv.2 i)).neg

/-- The exact form printed in (59), with interactions expressed in zero
coordinates and the preserved enhanced mass. -/
theorem glContourZeroDrift_eq_reciprocalSeries (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i : ℕ) :
    glContourZeroDrift θ v i =
      (1 - θ / 2) * glReciprocalZero v i + (glReciprocalZero v i)^2 *
        ((∑' j, if j = i then 0 else (glReciprocalZero v i - glReciprocalZero v j)⁻¹) +
          ((∑' j, v.val.1 j) - v.val.2)) := by
  simp_rw [reciprocalGapInv_eq_neg_interaction v hv i, tsum_neg]
  unfold glContourZeroDrift ISDE.enhancedInteraction ISDE.excessParticleMass ISDE.mass
  rw [positiveISDEOmega_particles, positiveISDEOmega_gamma]
  ring

/-- The normalized contour residue reads exactly the real zero drift. -/
theorem normalized_circleIntegral_glLogarithmicDriftDerivative (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) (i : ℕ) {c : ℂ} {r : ℝ}
    (hRoot : (glReciprocalZero v i : ℂ) ∈ ball c r)
    (hOther : ∀ j ≠ i, (glReciprocalZero v j : ℂ) ∉ closedBall c r) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ z in C(c,r), z * deriv (glLogarithmicDrift θ (positiveCanonicalHomeomorph v).val) z) =
        (glContourZeroDrift θ v i : ℂ) := by
  let f := positiveCanonicalHomeomorph v
  let u : ℂ := (glReciprocalZero v i : ℝ)
  have hU : f.val.val u = 0 := (glPositiveEntire_eq_zero_iff v hv u).2 ⟨i, rfl⟩
  have hS := glPositiveEntire_deriv_at_reciprocal_ne_zero v hv i
  have hNo : ∀ z ∈ closedBall c r, z ≠ u → f.val.val z ≠ 0 := by
    intro z hz hne hZero
    obtain ⟨j, rfl⟩ := (glPositiveEntire_eq_zero_iff v hv z).mp hZero
    exact hOther j (fun h => hne (by rw [h])) hz
  have hK : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [circleIntegral_glLogarithmicDriftDerivative_of_simpleRoot θ f.val hRoot hU hS hNo,
    ← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  change (1 - (θ : ℂ) / 2) * u + u^2 * logDeriv (dslope f.val.val u) u = _
  rw [glPositiveEntire_regularPart_eq_neg_enhancedInteraction v hv i]
  unfold glContourZeroDrift
  push_cast
  dsimp only [u]
  ring

/-- With diagonal reciprocal-zero bracket `Xᵢ²`, applying the inverse
Itô map gives equation (60), including the excess mass in the drift. -/
theorem glInverseZeroItoDrift_eq_particleDrift_add_surplus (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) (i : ℕ) :
    -(v.val.1 i)^2 * glContourZeroDrift θ v i + v.val.1 i =
      glParticleDrift θ v i + (v.val.2 - ∑' j, v.val.1 j) := by
  let x := v.val.1 i
  have hx : x ≠ 0 := (hv.2 i).ne'
  let J : ℝ := ∑' j, ISDE.interaction v.val.1 i j
  let e := v.val.2 - ∑' j, v.val.1 j
  change -x^2 * ((1 - θ/2) * x⁻¹ - x⁻¹^2 * (e+J)) + x = θ / 2 * x + J + e
  field_simp [hx]
  ring

/-- Equation (60) is the checked enhanced drift already used for the
Brownian reconstruction and positive-time mass balance. -/
theorem glInverseZeroItoDrift_eq_enhancedParticleDrift (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) (i : ℕ) :
    -(v.val.1 i)^2 * glContourZeroDrift θ v i + v.val.1 i =
      ISDE.enhancedParticleDrift (-θ) i (positiveISDEOmega v) := by
  rw [glInverseZeroItoDrift_eq_particleDrift_add_surplus θ v hv i, ISDE.enhancedParticleDrift_eq]
  simp only [positiveISDEOmega_particles, positiveISDEOmega_gamma, ISDE.mass, glParticleDrift,
    ISDE.interaction, neg_div, neg_neg]
  ring

end GLNSpde
