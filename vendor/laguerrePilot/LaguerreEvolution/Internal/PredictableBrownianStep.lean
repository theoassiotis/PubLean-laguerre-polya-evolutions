module

public import LaguerreEvolution.Internal.BrownianIncrements
import Mathlib.Tactic

/-! A left-end measurable L² coefficient times a future Brownian increment.
Independence from the supplied filtration is explicit; isometry is proved. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace LaguerreGeneral.Internal

lemma indepFun_of_filtered_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : StronglyMeasurable[m] X)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) m P) : IndepFun X Y P := by
  exact (indep_of_indep_of_le_right hind hX.measurable.comap_le).symm

lemma predictable_brownian_step_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (s t : ℝ≥0) (ξ : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P)
    (hind : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    MemLp (fun ω => ξ ω * (B t ω - B s ω)) 2 P :=
  indepFun_memLp_two_mul (indepFun_of_filtered_measurable hξ hind) hξ2
    (brownian_increment_memLp_two hB s t)

lemma predictable_brownian_step_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (s t : ℝ≥0) (hst : s ≤ t) (ξ : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P)
    (hind : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (∫ ω, (ξ ω * (B t ω - B s ω)) ^ 2 ∂P) =
      ((t : ℝ) - s) * ∫ ω, ξ ω ^ 2 ∂P := by
  rw [indepFun_integral_mul_sq (indepFun_of_filtered_measurable hξ hind) hξ2
    (brownian_increment_memLp_two hB s t), brownian_increment_integral_sq hB s t hst, mul_comm]

set_option backward.isDefEq.respectTransparency false in
lemma predictable_brownian_step_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (s t : ℝ≥0) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P)
    (hind : Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    P[fun ω => ξ ω * (B t ω - B s ω) | ℱ s] =ᵐ[P] 0 := by
  have hprod := (predictable_brownian_step_memLp_two hB ℱ s t ξ hξ hξ2 hind).integrable (by norm_num)
  have hpull := condExp_mul_of_stronglyMeasurable_left hξ hprod
    ((hB.integrable_eval t).sub (hB.integrable_eval s))
  have hzero := brownian_increment_condExp_zero hB ℱ hBadp s t hind
  filter_upwards [hpull, hzero] with ω hp hz
  simp only [Pi.mul_apply, hz, Pi.zero_apply, mul_zero] at hp
  convert! hp using 1

set_option backward.isDefEq.respectTransparency false in
lemma integral_mul_eq_zero_of_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (hXm : StronglyMeasurable[m] X) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hzero : P[Y | m] =ᵐ[P] 0) : (∫ ω, X ω * Y ω ∂P) = 0 := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hXm (hX.integrable_mul hY)
    (hY.integrable (by norm_num))
  have hz : P[X * Y | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hzero] with ω hp hy
    simpa only [Pi.mul_apply, hy, Pi.zero_apply, mul_zero] using hp
  rw [← integral_condExp hm]
  have hi := integral_congr_ae hz
  simp only [Pi.zero_apply, integral_zero] at hi
  convert! hi using 1

set_option backward.isDefEq.respectTransparency false in
lemma integral_sq_add_of_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (hXm : StronglyMeasurable[m] X) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hzero : P[Y | m] =ᵐ[P] 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂P) = (∫ ω, X ω ^ 2 ∂P) + ∫ ω, Y ω ^ 2 ∂P := by
  have hcross := integral_mul_eq_zero_of_condExp_zero hm hXm hX hY hzero
  have heq : (fun ω => (X ω + Y ω) ^ 2) = (fun ω => X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2) := by
    funext ω
    ring
  have hiXY : Integrable (fun ω => X ω * Y ω) P := by
    convert! hX.integrable_mul hY using 1
  have hiSum : Integrable (fun ω => X ω ^ 2 + 2 * (X ω * Y ω)) P := by
    convert! hX.integrable_sq.add (hiXY.const_mul 2) using 1
  rw [heq, integral_add hiSum hY.integrable_sq,
    integral_add hX.integrable_sq (hiXY.const_mul 2),
    integral_const_mul, hcross, mul_zero, add_zero]

end LaguerreGeneral.Internal
