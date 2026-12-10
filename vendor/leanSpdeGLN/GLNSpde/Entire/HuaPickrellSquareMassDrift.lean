import GLNSpde.Draft.Conditional
import GLNSpde.Entire.HuaPickrellSquareMassInteraction

/-! The reciprocal and square drift coefficients (70) and (72), and
the removal of their excess term in Proposition 1.8. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

/-- The drift (70) before elimination of the excess square mass. -/
def hpEnhancedReciprocalDrift (s : ℂ) (v : Upsilon) (i : ZeroIndex) : ℝ :=
  hpReciprocalDrift s (signedParticle v) v.val.2.2.1 i +
    2 * (hpSquareMassExcess v / signedParticle v i)

/-- The Itô drift for one quarter of a positive reciprocal coordinate
squared, as in (72). -/
theorem hpEnhancedReciprocalDrift_quarterSquare (s : ℂ) (v : Upsilon) (i : ℕ)
    (hi : v.val.1 i ≠ 0) :
    v.val.1 i / 2 * hpEnhancedReciprocalDrift s v (.inr i) +
      (Real.sqrt 2 * v.val.1 i) ^ 2 / 4 =
    -(s.re + 1 / 2) * v.val.1 i ^ 2 +
      (∑' j, hpSquaredInteraction (signedParticle v) (.inr i) j) +
      v.val.2.2.1 * v.val.1 i + hpSquareMassExcess v := by
  let y := signedParticle v
  have hterm :
      y (.inr i) * (∑' j, if j = (Sum.inr i : ZeroIndex) then 0
        else (y j)^2 / (y (.inr i) - y j)) =
        ∑' j, hpSquaredInteraction y (.inr i) j := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hj : j = Sum.inr i
    · subst j
      simp [hpSquaredInteraction]
    · simp only [ite_eq_right hj, hpSquaredInteraction, mul_div_assoc]
  have hn : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [hpEnhancedReciprocalDrift, hpReciprocalDrift]
  change y (.inr i) / 2 *
      (-2 * (s.re + 1) * y (.inr i) +
        2 * (∑' j, if j = (Sum.inr i : ZeroIndex) then 0
          else (y j)^2 / (y (.inr i) - y j)) + 2 * v.val.2.2.1 +
        2 * (hpSquareMassExcess v / y (.inr i))) + (Real.sqrt 2 * y (.inr i)) ^ 2 / 4 =
      -(s.re + 1 / 2) * y (.inr i) ^ 2 + (∑' j, hpSquaredInteraction y (.inr i) j) +
        v.val.2.2.1 * y (.inr i) + hpSquareMassExcess v
  rw [← hterm, mul_pow, hn]
  have hy : y (.inr i) ≠ 0 := hi
  field_simp [hy]
  ring

/-- The source's enhanced and final reciprocal drift integrals agree
once the nonnegative time-integrated excess is zero. -/
theorem timeIntegral_hpEnhancedReciprocalDrift_eq (s : ℂ) (p : Path Upsilon)
    (T : Time) (i : ZeroIndex)
    (h : timeIntegral (fun t => hpSquareMassExcess (p t)) T = 0) :
    timeIntegral (fun t => hpEnhancedReciprocalDrift s (p t) i) T =
      timeIntegral (fun t => hpReciprocalDrift s (signedParticle (p t)) (p t).val.2.2.1 i) T := by
  simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  apply integral_congr_ae
  filter_upwards [hpSquareMass_ae_exact_of_timeIntegral_eq_zero p T h] with r hr
  have he : hpSquareMassExcess (p r.toNNReal) = 0 := sub_eq_zero.mpr hr
  simp [hpEnhancedReciprocalDrift, he]

end GLNSpde
