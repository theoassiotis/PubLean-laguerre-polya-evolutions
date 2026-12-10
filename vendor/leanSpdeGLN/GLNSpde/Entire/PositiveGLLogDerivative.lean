import GLNSpde.Entire.RiderValkoISDEState
import GLNSpde.Entire.PositivePathLimit
import GLNSpde.Entire.Calculus
import ISDE.Characteristic.CanonicalLogDerivative

/-! The logarithmic derivative of the GL entire function in (52) and
its real zero set. The canonical product identity is imported from ISDE. -/

noncomputable section
open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

/-- The canonical product on the receiving enhanced state is the same
entire function as the one used in the checked ISDE logarithmic derivative. -/
theorem positiveProduct_eq_isde_positiveEntire (v : UpsilonPlus) :
    positiveProduct v = ISDE.positiveEntire (positiveISDEOmega v) := by
  funext z
  rw [← E_positiveOVParameters]
  simp [ISDE.positiveEntire, OV.E, positiveOVParameters, OV.Parameters.gamma2,
    OV.canonicalProduct, OV.factor]

/-- Every zero of a positive canonical product is reciprocal to a particle. -/
theorem positiveProduct_eq_zero_iff (v : UpsilonPlus) (z : ℂ) :
    positiveProduct v z = 0 ↔ ∃ i, z * (v.val.1 i : ℂ) = 1 := by
  rw [positiveProduct_eq_isde_positiveEntire, ISDE.positiveEntire_eq_zero_iff]
  rfl

theorem positiveProduct_ne_zero_of_im_ne_zero (v : UpsilonPlus) (z : ℂ) (hz : z.im ≠ 0) :
    positiveProduct v z ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := (positiveProduct_eq_zero_iff v z).mp h
  have hIm : z.im * v.val.1 i = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hi
  have hX := (mul_eq_zero.mp hIm).resolve_left hz
  simp [hX] at hi

private theorem summable_positiveLogFraction (v : UpsilonPlus) (z : ℂ) :
    Summable (fun i => -(v.val.1 i : ℂ) / (1 - z * (v.val.1 i : ℂ))) := by
  have hx : Tendsto (fun i => (v.val.1 i : ℂ)) cofinite (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp v.property.2.1.tendsto_cofinite_zero
  have hq : Tendsto (fun i => (1 - z * (v.val.1 i : ℂ))⁻¹) cofinite (𝓝 1) := by
    have hden : Tendsto (fun i => 1 - z * (v.val.1 i : ℂ)) cofinite (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hx.const_mul z)
    simpa only [inv_one] using hden.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
  have hb : ∀ᶠ i in cofinite, ‖(1 - z * (v.val.1 i : ℂ))⁻¹‖ < 2 :=
    ((continuous_norm.tendsto (1 : ℂ)).comp hq).eventually_lt_const (by simp)
  apply (v.property.2.1.mul_right 2).of_norm_bounded_eventually
  filter_upwards [hb] with i hi
  rw [div_eq_mul_inv, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (v.property.1.2 i)]
  exact mul_le_mul_of_nonneg_left hi.le (v.property.1.2 i)

/-- Exact logarithmic derivative (52), with the enhanced mass correction,
at every complex argument off the actual zero set. -/
theorem positiveProduct_logDerivative (v : UpsilonPlus) (z : ℂ) (hz : positiveProduct v z ≠ 0) :
    deriv (positiveProduct v) z / positiveProduct v z =
      (∑' i, -(v.val.1 i : ℂ) / (1 - z * (v.val.1 i : ℂ))) +
        ((∑' i, v.val.1 i : ℝ) - v.val.2 : ℝ) := by
  have hden (i : ℕ) : 1 - z * (v.val.1 i : ℂ) ≠ 0 := fun h =>
    hz ((positiveProduct_eq_zero_iff v z).mpr ⟨i, (sub_eq_zero.mp h).symm⟩)
  rw [positiveProduct_eq_isde_positiveEntire] at hz ⊢
  rw [ISDE.positiveEntire_logDerivative _ z hz]
  change -(v.val.2 : ℂ) + (∑' i, -z * (v.val.1 i : ℂ)^2 / (1 - z * (v.val.1 i : ℂ))) = _
  have he (i : ℕ) : -z * (v.val.1 i : ℂ)^2 / (1 - z * (v.val.1 i : ℂ)) =
      -(v.val.1 i : ℂ) / (1 - z * (v.val.1 i : ℂ)) + (v.val.1 i : ℂ) := by
    field_simp [hden i]
    ring
  simp_rw [he]
  rw [(summable_positiveLogFraction v z).tsum_add (Complex.summable_ofReal.mpr v.property.2.1),
    ← Complex.ofReal_tsum]
  push_cast
  ring

/-- The statewise logarithmic derivative of a positive entire function. -/
def positiveLogDerivative (f : LPPlus) (z : ℂ) : ℂ := deriv f.val.val z / f.val.val z

theorem positiveLogDerivative_ne_pole (f : LPPlus) (z : ℂ) (hz : z.im ≠ 0) :
    f.val.val z ≠ 0 := by
  obtain ⟨v, hv⟩ := f.property
  rw [hv z]
  exact positiveProduct_ne_zero_of_im_ne_zero v z hz

theorem continuous_positiveLogDerivative (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun f : LPPlus => positiveLogDerivative f z) := by
  have he : Continuous (fun f : Entire => f.val z) :=
    (continuous_eval_const z).comp continuous_subtype_val
  exact ((he.comp continuous_entireDeriv).comp continuous_subtype_val).div
    (he.comp continuous_subtype_val) (fun f => positiveLogDerivative_ne_pole f z hz)

end GLNSpde
