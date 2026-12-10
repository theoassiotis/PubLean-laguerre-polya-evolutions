module
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The real phase-coordinate Jacobian

The literal real fractional-linear map has inverse parameters (c,-t) on
the actual denominator charts, derivative 1/(c-ta)², and a null pole on
both sides. Its full nonnegative change-of-variables identity is proved
for every c²+t²=1 and every nonnegative test, without a global monotonicity
or test-measurability premise.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace CauchyMoments

/-- The real diagonal coordinate of a one-coordinate unitary phase action.
Its chart is the complement of the pole c-t*a=0. -/
@[expose] def phaseMobius (c t a : ℝ) : ℝ := (t+c*a)/(c-t*a)

theorem phaseMobius_inverse_denominator (c t a : ℝ) (hc : c^2+t^2=1)
    (hd : c-t*a≠0) : c+t*phaseMobius c t a=(c-t*a)⁻¹ := by
  unfold phaseMobius
  field_simp
  nlinarith only [hc]

theorem phaseMobius_left_inv (c t a : ℝ) (hc : c^2+t^2=1) (hd : c-t*a≠0) :
    phaseMobius c (-t) (phaseMobius c t a)=a := by
  have he := phaseMobius_inverse_denominator c t a hc hd
  simp only [phaseMobius,neg_mul,sub_neg_eq_add] at he ⊢
  rw [he,div_inv_eq_mul]
  field_simp
  linear_combination a*hc

theorem hasDerivAt_phaseMobius (c t a : ℝ) (hc : c^2+t^2=1) (hd : c-t*a≠0) :
    HasDerivAt (phaseMobius c t) (1/(c-t*a)^2) a := by
  have hn : HasDerivAt (fun x : ℝ => t+c*x) c a := by
    simpa using ((hasDerivAt_id a).const_mul c).const_add t
  have hden : HasDerivAt (fun x : ℝ => c-t*x) (-t) a := by
    simpa using ((hasDerivAt_id a).const_mul t).const_sub c
  change HasDerivAt (fun x : ℝ => (t+c*x)/(c-t*x)) _ a
  convert hn.div hden hd using 1
  field_simp
  nlinarith only [hc]

theorem phaseMobius_injOn (c t : ℝ) (hc : c^2+t^2=1) :
    Set.InjOn (phaseMobius c t) {a | c-t*a≠0} := by
  intro a ha b hb he
  have hi := congrArg (phaseMobius c (-t)) he
  rwa [phaseMobius_left_inv c t a hc ha,phaseMobius_left_inv c t b hc hb] at hi

theorem phaseMobius_image_domain (c t : ℝ) (hc : c^2+t^2=1) :
    phaseMobius c t '' {a | c-t*a≠0}={b | c+t*b≠0} := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    change c+t*phaseMobius c t a≠0
    rw [phaseMobius_inverse_denominator c t a hc ha]
    exact inv_ne_zero ha
  · intro hb
    change c+t*b≠0 at hb
    have hc' : c^2+(-t)^2=1 := by nlinarith only [hc]
    have hb' : c-(-t)*b≠0 := by simpa only [neg_mul,sub_neg_eq_add] using hb
    refine ⟨phaseMobius c (-t) b,?_,?_⟩
    · change c-t*phaseMobius c (-t) b≠0
      have hd := phaseMobius_inverse_denominator c (-t) b hc' hb'
      simp only [neg_mul] at hd
      rw [←sub_eq_add_neg] at hd
      rw [hd]
      simpa only [neg_mul] using inv_ne_zero hb'
    · simpa only [neg_neg] using phaseMobius_left_inv c (-t) b hc' hb'

theorem ae_phaseMobius_denominator_ne_zero (c t : ℝ) (hc : c^2+t^2=1) :
    ∀ᵐ a : ℝ,c-t*a≠0 := by
  by_cases ht : t=0
  · have hcn : c≠0 := by intro he; simp [he,ht] at hc
    exact Eventually.of_forall (fun a => by simpa only [ht,zero_mul,sub_zero] using hcn)
  · have ha : ∀ᵐ a : ℝ,a≠c/t := by exact (volume : Measure ℝ).ae_ne (c/t)
    filter_upwards [ha] with a ha
    intro hd
    apply ha
    apply (eq_div_iff ht).mpr
    nlinarith only [hd]

/-- Exact one-dimensional Jacobian formula, including removal of the pole
on both sides. No measurability condition on the nonnegative test is needed. -/
theorem lintegral_phaseMobius (c t : ℝ) (hc : c^2+t^2=1) (g : ℝ → ℝ≥0∞) :
    (∫⁻ a : ℝ,ENNReal.ofReal (1/(c-t*a)^2)*g (phaseMobius c t a))=∫⁻ b : ℝ,g b := by
  have hs : MeasurableSet {a : ℝ | c-t*a≠0} :=
    (isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const).measurableSet
  have hmain := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun a ha => (hasDerivAt_phaseMobius c t a hc ha).hasDerivWithinAt)
    (phaseMobius_injOn c t hc) g
  rw [phaseMobius_image_domain c t hc] at hmain
  have hsource : (volume : Measure ℝ).restrict {a | c-t*a≠0}=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_phaseMobius_denominator_ne_zero c t hc)
  have htarget : (volume : Measure ℝ).restrict {b | c+t*b≠0}=volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ b : ℝ,c+t*b≠0
    simpa only [neg_mul,sub_neg_eq_add] using
      ae_phaseMobius_denominator_ne_zero c (-t) (by nlinarith only [hc])
  rw [hsource,htarget] at hmain
  have habs : ∀ a : ℝ,|1/(c-t*a)^2|=1/(c-t*a)^2 := fun a => abs_of_nonneg (by positivity)
  simpa only [habs] using hmain.symm

end CauchyMoments
end
