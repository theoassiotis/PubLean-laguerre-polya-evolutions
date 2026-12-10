import GLNSpde.Entire.PositiveGLLogDerivative
import GLNSpde.Entire.HuaPickrellSimpleResidue
import GLNSpde.Entire.HuaPickrellReciprocalGraph
import ISDE.Characteristic.EnhancedDrift

/-! The zeros and regular parts of the positive canonical product used
in the contour proof of Proposition 2.20, equations (57)–(60). -/

noncomputable section

open Set Filter Complex
open scoped Topology

namespace GLNSpde
open Draft

/-- The positive labeled zero `Xᵢ = 1/xᵢ` of the canonical entire function. -/
def glReciprocalZero (v : UpsilonPlus) (i : ℕ) : ℝ := (v.val.1 i)⁻¹

theorem glReciprocalZero_pos (v : UpsilonPlus) (hv : strictPositive v.val.1) (i : ℕ) :
    0 < glReciprocalZero v i := inv_pos.mpr (hv.2 i)

theorem strictMono_glReciprocalZero (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    StrictMono (glReciprocalZero v) := fun i j hij =>
  (inv_lt_inv₀ (hv.2 i) (hv.2 j)).mpr (hv.1 hij)

/-- The strict positive state labels the entire zero set by reciprocals. -/
theorem glPositiveEntire_eq_zero_iff (v : UpsilonPlus) (hv : strictPositive v.val.1) (z : ℂ) :
    (positiveCanonicalHomeomorph v).val.val z = 0 ↔ ∃ i, z = (glReciprocalZero v i : ℂ) := by
  rw [positiveCanonicalHomeomorph_apply, positiveProduct_eq_zero_iff]
  apply exists_congr
  intro i
  have hx : (v.val.1 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv.2 i).ne'
  change z * (v.val.1 i : ℂ) = 1 ↔ z = ((v.val.1 i)⁻¹ : ℝ)
  rw [Complex.ofReal_inv]
  constructor
  · intro h
    simpa only [mul_assoc, mul_inv_cancel₀ hx, mul_one, one_mul] using
      congrArg (fun q : ℂ => q * (v.val.1 i : ℂ)⁻¹) h
  · rintro rfl
    exact inv_mul_cancel₀ hx

/-- Equation (57) in its literal reciprocal-pole form. -/
theorem glLogDerivative_eq_reciprocalSeries (v : UpsilonPlus) (hv : strictPositive v.val.1) (z : ℂ)
    (hz : (positiveCanonicalHomeomorph v).val.val z ≠ 0) :
    logDeriv (positiveCanonicalHomeomorph v).val.val z =
      (∑' j, (z - (glReciprocalZero v j : ℂ))⁻¹) +
        ((∑' j, v.val.1 j : ℝ) - v.val.2 : ℝ) := by
  have hF : ((positiveCanonicalHomeomorph v).val.val : ℂ → ℂ) = positiveProduct v :=
    funext (positiveCanonicalHomeomorph_apply v)
  rw [hF] at hz
  rw [logDeriv_apply, hF, positiveProduct_logDerivative v z hz]
  congr 1
  apply tsum_congr
  intro j
  let a : ℂ := v.val.1 j
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (hv.2 j).ne'
  have hN : 1 - z * a ≠ 0 := fun h =>
    hz ((positiveProduct_eq_zero_iff v z).mpr ⟨j, (sub_eq_zero.mp h).symm⟩)
  have he : 1 - z*a = -a*(z-a⁻¹) := by rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ ha]; ring
  have hZ : z-a⁻¹ ≠ 0 := fun h => hN (by rw [he, h, mul_zero])
  change -a / (1 - z*a) = (z - ((v.val.1 j)⁻¹ : ℝ))⁻¹
  rw [Complex.ofReal_inv, he]
  change -a / (-a * (z - a⁻¹)) = (z-a⁻¹)⁻¹
  apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr ha) hZ)).mpr
  rw [mul_left_comm, inv_mul_cancel₀ hZ, mul_one]

private theorem canonicalProduct_omitParticle_eq_erase (a : ISDE.OmegaPlus) (i : ℕ) (z : ℂ) :
    OV.canonicalProduct (ISDE.particles (ISDE.omitParticle i a)).val z =
      OV.canonicalProduct (eraseCanonicalCoefficient (ISDE.particles a).val i) z := by
  let x := (ISDE.particles a).val
  let b := eraseCanonicalCoefficient x i
  let k (j : ℕ) := if j < i then j else j + 1
  have hK : StrictMono k := by
    intro j l hjl
    unfold k
    split_ifs <;> omega
  let F (j : ℕ) := OV.factor (z * (b j : ℂ))
  have hSupport : Function.mulSupport F ⊆ range k := by
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hj (by simp [F, b, eraseCanonicalCoefficient])
    by_cases h : j < i
    · exact ⟨j, ite_eq_left h⟩
    · refine ⟨j-1, ?_⟩
      have hk : ¬ j - 1 < i := by omega
      rw [show k (j-1) = j-1+1 from ite_eq_right hk]
      omega
  change (∏' j, OV.factor (z * ((ISDE.particles (ISDE.omitParticle i a)).val j : ℂ))) = ∏' j, F j
  rw [← hK.injective.tprod_eq hSupport]
  apply tprod_congr
  intro j
  change OV.factor (z * ((ISDE.particles (ISDE.omitParticle i a)).val j : ℂ)) = OV.factor (z * (b (k j) : ℂ))
  by_cases h : j < i
  · rw [ISDE.particles_omitParticle_of_lt h, show k j = j from ite_eq_left h,
      show b j = x j from ite_eq_right h.ne]
  · rw [ISDE.particles_omitParticle_of_le (not_lt.mp h), show k j = j+1 from ite_eq_right h,
      show b (j+1) = x (j+1) from ite_eq_right (by omega)]

/-- The canonical entire function factors by the exact positive linear
factor, and the omitted product uses enhanced mass reduced by that particle. -/
theorem glPositiveEntire_linearFactor (v : UpsilonPlus) (i : ℕ) (z : ℂ) :
    (positiveCanonicalHomeomorph v).val.val z =
      (1 - z * (v.val.1 i : ℂ)) * ISDE.positiveEntire (ISDE.omitParticle i (positiveISDEOmega v)) z := by
  let a := positiveISDEOmega v
  have hP := canonicalProduct_omitParticle_eq_erase a i z
  have hE : Complex.exp (-(v.val.2 : ℂ) * z) * Complex.exp (z * (v.val.1 i : ℂ)) =
      Complex.exp (-((v.val.2 - v.val.1 i : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [positiveCanonicalHomeomorph_apply, positiveProduct_eq_isde_positiveEntire]
  change ISDE.positiveEntire a z = _
  simp only [ISDE.positiveEntire, ISDE.gamma_omitParticle]
  rw [hP, canonicalProduct_eq_mul_erase _ (ISDE.summable_particle_sq a) i z, OV.factor]
  change Complex.exp (-(v.val.2 : ℂ) * z) *
      ((1-z*(v.val.1 i : ℂ)) * Complex.exp (z*(v.val.1 i : ℂ)) * _) =
    (1-z*(v.val.1 i : ℂ)) * (Complex.exp (-((v.val.2-v.val.1 i : ℝ) : ℂ) * z) * _)
  rw [← hE]
  ring

/-- After removing `z − Xᵢ`, the derivative quotient is a nonzero
constant times the omitted canonical entire function. -/
theorem glPositiveEntire_dslope_eq_omitted (v : UpsilonPlus) (i : ℕ) (hi : v.val.1 i ≠ 0) :
    dslope (positiveCanonicalHomeomorph v).val.val (glReciprocalZero v i : ℂ) =
      fun z => -(v.val.1 i : ℂ) * ISDE.positiveEntire (ISDE.omitParticle i (positiveISDEOmega v)) z := by
  let u : ℂ := (glReciprocalZero v i : ℝ)
  let g (z : ℂ) := -(v.val.1 i : ℂ) * ISDE.positiveEntire (ISDE.omitParticle i (positiveISDEOmega v)) z
  have hC : (v.val.1 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  have hLin (z : ℂ) : (z-u) * -(v.val.1 i : ℂ) = 1 - z*(v.val.1 i : ℂ) := by
    rw [show u = (v.val.1 i : ℂ)⁻¹ from Complex.ofReal_inv _]
    rw [sub_mul, mul_neg, mul_neg, inv_mul_cancel₀ hC]
    ring
  have hF : ((positiveCanonicalHomeomorph v).val.val : ℂ → ℂ) = fun z => (z-u) • g z := by
    funext z
    rw [glPositiveEntire_linearFactor v i z]
    simp only [smul_eq_mul, g, ← mul_assoc, hLin]
  have hg : Differentiable ℂ g := (ISDE.differentiable_positiveEntire _).const_mul _
  funext z
  change dslope (positiveCanonicalHomeomorph v).val.val u z = g z
  by_cases hz : z = u
  · subst z
    rw [dslope_same, hF]
    simpa only [smul_eq_mul, id_eq, sub_self, one_mul, zero_mul, add_zero] using
      (((hasDerivAt_id u).sub_const u).fun_mul (hg u).hasDerivAt).deriv
  · rw [hF, dslope_sub_smul_of_ne g hz]

/-- Every positive reciprocal zero is simple on the strict chamber. -/
theorem glPositiveEntire_deriv_at_reciprocal_ne_zero (v : UpsilonPlus) (hv : strictPositive v.val.1) (i : ℕ) :
    deriv (positiveCanonicalHomeomorph v).val.val (glReciprocalZero v i : ℂ) ≠ 0 := by
  rw [← dslope_same, glPositiveEntire_dslope_eq_omitted v i (hv.2 i).ne']
  refine mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hv.2 i).ne')) ?_
  rw [glReciprocalZero, Complex.ofReal_inv]
  exact ISDE.positiveEntire_omitParticle_ne_zero (positiveISDEOmega v) hv i

/-- The regular part of the logarithmic derivative is the negative of
the enhanced interaction, including the mass surplus in (60). -/
theorem glPositiveEntire_regularPart_eq_neg_enhancedInteraction (v : UpsilonPlus)
    (hv : strictPositive v.val.1) (i : ℕ) :
    logDeriv (dslope (positiveCanonicalHomeomorph v).val.val (glReciprocalZero v i : ℂ))
      (glReciprocalZero v i : ℂ) = -(ISDE.enhancedInteraction (positiveISDEOmega v) i : ℂ) := by
  let a := positiveISDEOmega v
  let g := ISDE.positiveEntire (ISDE.omitParticle i a)
  let u : ℂ := (glReciprocalZero v i : ℝ)
  have hC : (v.val.1 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv.2 i).ne'
  have hg : g u ≠ 0 := by
    rw [show u = ((ISDE.particles a).val i : ℂ)⁻¹ from Complex.ofReal_inv _]
    exact ISDE.positiveEntire_omitParticle_ne_zero a hv i
  have hG := ((ISDE.differentiable_positiveEntire (ISDE.omitParticle i a)) u).hasDerivAt
  have hD : deriv (fun z => g z ^ 2) u = 2 * g u * deriv g u := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hG.fun_pow 2).deriv
  have hR : deriv (fun z => g z ^ 2) u / g u ^ 2 = 2 * logDeriv g u := by
    rw [hD, logDeriv_apply]
    field_simp [hg]
  have hSeries := ISDE.neg_half_omittedSquare_logDerivative a hv i
  dsimp only at hSeries
  have hU : u = ((ISDE.particles a).val i : ℂ)⁻¹ := Complex.ofReal_inv _
  rw [← hU] at hSeries
  change -(1/2:ℂ) * (deriv (fun z => g z ^ 2) u / g u ^ 2) = (ISDE.enhancedInteraction a i : ℂ) at hSeries
  rw [hR] at hSeries
  rw [glPositiveEntire_dslope_eq_omitted v i (hv.2 i).ne', logDeriv_const_mul _ _ (neg_ne_zero.mpr hC)]
  change logDeriv g u = _
  linear_combination -hSeries

end GLNSpde
