module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! Increment and independent-product facts for a given Brownian process.
No Brownian existence or source diffusion is assumed to have been constructed. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma indepFun_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun ω => X ω * Y ω) 2 P := by
  apply (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)).mpr
  have hsq := (hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    hX.integrable_sq hY.integrable_sq
  convert! hsq using 1
  ext ω
  simp only [Function.comp_def, id_eq, Pi.mul_apply, mul_pow]

set_option backward.isDefEq.respectTransparency false in
lemma indepFun_integral_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ ω, (X ω * Y ω) ^ 2 ∂P) = (∫ ω, X ω ^ 2 ∂P) * ∫ ω, Y ω ^ 2 ∂P := by
  have h := (hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
    hX.integrable_sq.aestronglyMeasurable hY.integrable_sq.aestronglyMeasurable
  simpa only [Function.comp_def, id_eq, Pi.mul_apply, mul_pow] using h

lemma brownian_increment_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    MemLp (fun ω => B t ω - B s ω) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.sub
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

lemma brownian_increment_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    (∫ ω, B t ω - B s ω ∂P) = 0 := by
  rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s),
    hB.integral_eval t, hB.integral_eval s, sub_self]

set_option backward.isDefEq.respectTransparency false in
lemma brownian_increment_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, (B t ω - B s ω) ^ 2 ∂P) = (t : ℝ) - s := by
  have hv := (hB.hasLaw_sub t s).variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral
    ((hB.aemeasurable t).sub (hB.aemeasurable s))] at hv
  simp only [Pi.sub_apply] at hv
  rw [brownian_increment_integral hB s t] at hv
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  simp only [sub_zero, coe_nndist, Real.dist_eq] at hv
  have hv' : (∫ ω, (B t ω - B s ω) ^ 2 ∂P) = |(t : ℝ) - s| := by
    convert! hv using 1
  exact hv'.trans (abs_of_nonneg (sub_nonneg.mpr hst'))

set_option backward.isDefEq.respectTransparency false in
lemma brownian_increment_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (s t : ℝ≥0)
    (hind : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    P[fun ω => B t ω - B s ω | ℱ s] =ᵐ[P] 0 := by
  have hm := ((hBadp t).mono (ℱ.le t)).sub ((hBadp s).mono (ℱ.le s))
  have h := condExp_indep_eq hm.measurable.comap_le (ℱ.le s)
    (comap_measurable (fun ω => B t ω - B s ω)).stronglyMeasurable hind
  rw [brownian_increment_integral hB s t] at h
  convert! h using 1

set_option backward.isDefEq.respectTransparency false in
lemma brownian_martingale_of_filtered_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    Martingale B ℱ P := by
  refine ⟨hBadp, ?_⟩
  intro s t hst
  have h := brownian_increment_condExp_zero hB ℱ hBadp s t (hind s t hst)
  have hc := condExp_sub (hB.integrable_eval t) (hB.integrable_eval s) (ℱ s)
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hBadp s) (hB.integrable_eval s)] at hc
  filter_upwards [h, hc] with ω hω hcω
  exact sub_eq_zero.mp (hcω.symm.trans hω)

end LaguerreGeneral.Internal
