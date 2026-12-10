module

public import LaguerreEvolution.Internal.BrownianIntervalIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Covariances of elementary predictable Brownian increments on different
intervals. The coefficients may be correlated; their future noise is independent
of the specified past filtration. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace LaguerreGeneral.Internal

lemma weighted_brownian_increment_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a b u : ℝ≥0) (hau : a ≤ u) (hbu : b ≤ u) (ξ : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) :
    StronglyMeasurable[ℱ u] (fun ω => ξ ω * (B b ω - B a ω)) :=
  (hξ.mono (ℱ.mono hau)).mul
    (((hBadp b).mono (ℱ.mono hbu)).sub ((hBadp a).mono (ℱ.mono hau)))

set_option backward.isDefEq.respectTransparency false in
lemma predictable_two_coeff_increment_product {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (s t : ℝ≥0) (hst : s ≤ t) (ξ η : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ s] η)
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P)
    (hind : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (∫ ω, (ξ ω * (B t ω - B s ω)) * (η ω * (B t ω - B s ω)) ∂P) =
      ((t : ℝ) - s) * ∫ ω, ξ ω * η ω ∂P := by
  have hi := (indepFun_of_filtered_measurable (hξ.mul hη) hind).comp
    measurable_id (measurable_id.pow_const 2)
  have hf := hi.integral_fun_mul_eq_mul_integral
    (hξ2.integrable_mul hη2).aestronglyMeasurable
    (brownian_increment_memLp_two hB s t).integrable_sq.aestronglyMeasurable
  have heq : (fun ω => (ξ ω * (B t ω - B s ω)) * (η ω * (B t ω - B s ω))) =
      (fun ω => (ξ ω * η ω) * (B t ω - B s ω) ^ 2) := by
    funext ω
    ring
  rw [heq]
  have hf' : (∫ ω, (ξ ω * η ω) * (B t ω - B s ω) ^ 2 ∂P) =
      (∫ ω, ξ ω * η ω ∂P) * ∫ ω, (B t ω - B s ω) ^ 2 ∂P := by
    simp only [Function.comp_def, id_eq, Pi.mul_apply] at hf
    convert! hf using 1
  rw [hf', brownian_increment_integral_sq hB s t hst, mul_comm]

set_option backward.isDefEq.respectTransparency false in
lemma predictable_increment_product_same_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a c b : ℝ≥0) (hac : a ≤ c) (hcb : c ≤ b) (ξ η : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hη : StronglyMeasurable[ℱ c] η)
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (∫ ω, (ξ ω * (B b ω - B a ω)) * (η ω * (B b ω - B c ω)) ∂P) =
      ((b : ℝ) - c) * ∫ ω, ξ ω * η ω ∂P := by
  have hX := predictable_brownian_step_memLp_two hB ℱ a c ξ hξ hξ2 (hind a c hac)
  have hY := predictable_brownian_step_memLp_two hB ℱ c b η hη hη2 (hind c b hcb)
  have hZ := predictable_brownian_step_memLp_two hB ℱ c b ξ
    (hξ.mono (ℱ.mono hac)) hξ2 (hind c b hcb)
  have hz := integral_mul_eq_zero_of_condExp_zero (ℱ.le c)
    (weighted_brownian_increment_measurable B ℱ hBadp a c c hac le_rfl ξ hξ) hX hY
    (predictable_brownian_step_condExp_zero hB ℱ hBadp c b η hη hη2 (hind c b hcb))
  have heq : (fun ω => (ξ ω * (B b ω - B a ω)) * (η ω * (B b ω - B c ω))) =
      (fun ω => (ξ ω * (B c ω - B a ω)) * (η ω * (B b ω - B c ω)) +
        (ξ ω * (B b ω - B c ω)) * (η ω * (B b ω - B c ω))) := by
    funext ω
    ring
  have hi1 : Integrable (fun ω => (ξ ω * (B c ω - B a ω)) * (η ω * (B b ω - B c ω))) P := by
    convert! hX.integrable_mul hY using 1
  have hi2 : Integrable (fun ω => (ξ ω * (B b ω - B c ω)) * (η ω * (B b ω - B c ω))) P := by
    convert! hZ.integrable_mul hY using 1
  rw [heq, integral_add hi1 hi2, hz, zero_add]
  exact predictable_two_coeff_increment_product hB ℱ c b hcb ξ η
    (hξ.mono (ℱ.mono hac)) hη hξ2 hη2 (hind c b hcb)

lemma predictable_increment_product_disjoint {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a b c d : ℝ≥0) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (ξ η : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hη : StronglyMeasurable[ℱ c] η)
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (∫ ω, (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B c ω)) ∂P) = 0 :=
  integral_mul_eq_zero_of_condExp_zero (ℱ.le c)
    (weighted_brownian_increment_measurable B ℱ hBadp a b c (hab.trans hbc) hbc ξ hξ)
    (predictable_brownian_step_memLp_two hB ℱ a b ξ hξ hξ2 (hind a b hab))
    (predictable_brownian_step_memLp_two hB ℱ c d η hη hη2 (hind c d hcd))
    (predictable_brownian_step_condExp_zero hB ℱ hBadp c d η hη hη2 (hind c d hcd))

set_option backward.isDefEq.respectTransparency false in
lemma predictable_increment_product_ordered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a b c d : ℝ≥0) (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (ξ η : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hη : StronglyMeasurable[ℱ c] η)
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (∫ ω, (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B c ω)) ∂P) =
      max (((min b d : ℝ≥0) : ℝ) - (c : ℝ)) 0 * ∫ ω, ξ ω * η ω ∂P := by
  by_cases hbc : b ≤ c
  · rw [predictable_increment_product_disjoint hB ℱ hBadp a b c d hab hbc hcd ξ η hξ hη hξ2 hη2 hind]
    have hh : (((min b d : ℝ≥0) : ℝ)) ≤ (c : ℝ) := (min_le_left b d).trans hbc
    rw [max_eq_right (sub_nonpos.mpr hh), zero_mul]
  · have hcb : c ≤ b := le_of_not_ge hbc
    by_cases hbd : b ≤ d
    · have hX := predictable_brownian_step_memLp_two hB ℱ a b ξ hξ hξ2 (hind a b hab)
      have hY := predictable_brownian_step_memLp_two hB ℱ c b η hη hη2 (hind c b hcb)
      have hZ := predictable_brownian_step_memLp_two hB ℱ b d η
        (hη.mono (ℱ.mono hcb)) hη2 (hind b d hbd)
      have hz := integral_mul_eq_zero_of_condExp_zero (ℱ.le b)
        (weighted_brownian_increment_measurable B ℱ hBadp a b b hab le_rfl ξ hξ) hX hZ
        (predictable_brownian_step_condExp_zero hB ℱ hBadp b d η
          (hη.mono (ℱ.mono hcb)) hη2 (hind b d hbd))
      have heq : (fun ω => (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B c ω))) =
          (fun ω => (ξ ω * (B b ω - B a ω)) * (η ω * (B b ω - B c ω)) +
            (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B b ω))) := by
        funext ω
        ring
      have hi1 : Integrable (fun ω => (ξ ω * (B b ω - B a ω)) * (η ω * (B b ω - B c ω))) P := by
        convert! hX.integrable_mul hY using 1
      have hi2 : Integrable (fun ω => (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B b ω))) P := by
        convert! hX.integrable_mul hZ using 1
      rw [heq, integral_add hi1 hi2, hz, add_zero,
        predictable_increment_product_same_right hB ℱ hBadp a c b hac hcb ξ η hξ hη hξ2 hη2 hind]
      have hh : (c : ℝ) ≤ (b : ℝ) := hcb
      rw [min_eq_left hbd, max_eq_left (sub_nonneg.mpr hh)]
    · have hdb : d ≤ b := le_of_not_ge hbd
      have hX := predictable_brownian_step_memLp_two hB ℱ a d ξ hξ hξ2 (hind a d (hac.trans hcd))
      have hY := predictable_brownian_step_memLp_two hB ℱ c d η hη hη2 (hind c d hcd)
      have hZ := predictable_brownian_step_memLp_two hB ℱ d b ξ
        (hξ.mono (ℱ.mono (hac.trans hcd))) hξ2 (hind d b hdb)
      have hz' := integral_mul_eq_zero_of_condExp_zero (ℱ.le d)
        (weighted_brownian_increment_measurable B ℱ hBadp c d d hcd le_rfl η hη) hY hZ
        (predictable_brownian_step_condExp_zero hB ℱ hBadp d b ξ
          (hξ.mono (ℱ.mono (hac.trans hcd))) hξ2 (hind d b hdb))
      have hz : (∫ ω, (ξ ω * (B b ω - B d ω)) * (η ω * (B d ω - B c ω)) ∂P) = 0 := by
        simpa only [mul_comm] using hz'
      have heq : (fun ω => (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B c ω))) =
          (fun ω => (ξ ω * (B d ω - B a ω)) * (η ω * (B d ω - B c ω)) +
            (ξ ω * (B b ω - B d ω)) * (η ω * (B d ω - B c ω))) := by
        funext ω
        ring
      have hi1 : Integrable (fun ω => (ξ ω * (B d ω - B a ω)) * (η ω * (B d ω - B c ω))) P := by
        convert! hX.integrable_mul hY using 1
      have hi2 : Integrable (fun ω => (ξ ω * (B b ω - B d ω)) * (η ω * (B d ω - B c ω))) P := by
        convert! hZ.integrable_mul hY using 1
      rw [heq, integral_add hi1 hi2, hz, add_zero,
        predictable_increment_product_same_right hB ℱ hBadp a c d hac hcd ξ η hξ hη hξ2 hη2 hind]
      have hh : (c : ℝ) ≤ (d : ℝ) := hcd
      rw [min_eq_right hdb, max_eq_left (sub_nonneg.mpr hh)]

set_option backward.isDefEq.respectTransparency false in
lemma predictable_increment_product_overlap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a b c d : ℝ≥0) (hab : a ≤ b) (hcd : c ≤ d) (ξ η : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hη : StronglyMeasurable[ℱ c] η)
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (∫ ω, (ξ ω * (B b ω - B a ω)) * (η ω * (B d ω - B c ω)) ∂P) =
      max (((min b d : ℝ≥0) : ℝ) - ((max a c : ℝ≥0) : ℝ)) 0 * ∫ ω, ξ ω * η ω ∂P := by
  by_cases hac : a ≤ c
  · rw [max_eq_right hac]
    exact predictable_increment_product_ordered hB ℱ hBadp a b c d hab hcd hac ξ η hξ hη hξ2 hη2 hind
  · have hca : c ≤ a := le_of_not_ge hac
    have h := predictable_increment_product_ordered hB ℱ hBadp c d a b hcd hab hca η ξ hη hξ hη2 hξ2 hind
    rw [max_eq_left hca]
    simpa only [min_comm, mul_comm] using h

end LaguerreGeneral.Internal
