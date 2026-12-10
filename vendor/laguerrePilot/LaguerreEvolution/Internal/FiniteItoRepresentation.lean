module

public import LaguerreEvolution.Internal.PredictableIntervalLp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Representation independence for arbitrary finite sums of elementary
predictable intervals, proved on actual time×probability L² classes. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory InnerProductSpace

namespace LaguerreGeneral.Internal

noncomputable def intervalInputFunctionCombination {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] (ℝ × Ω → ℝ) :=
  Finsupp.linearCombination ℝ predictableIntervalFunction

noncomputable def intervalIntegralFunctionCombination {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] (Ω → ℝ) :=
  Finsupp.linearCombination ℝ (fun q => fun ω => q.coefficient ω * (B q.stop ω - B q.start ω))

noncomputable def intervalInputCombination {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] ((ℝ × Ω) →₂[volume.prod P] ℝ) :=
  Finsupp.linearCombination ℝ predictableIntervalLp

noncomputable def intervalIntegralCombination {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] (Ω →₂[P] ℝ) :=
  Finsupp.linearCombination ℝ (predictableIntervalIntegralLp hB ℱ hind)

set_option backward.isDefEq.respectTransparency false in
lemma intervalCombinations_inner {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x y : PredictableInterval ℱ P →₀ ℝ) :
    ⟪intervalIntegralCombination hB ℱ hind x, intervalIntegralCombination hB ℱ hind y⟫_ℝ =
      ⟪intervalInputCombination ℱ P x, intervalInputCombination ℱ P y⟫_ℝ := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, inner_zero_left]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]
  | single q c =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, inner_zero_right]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
    | single r d =>
      simp only [intervalIntegralCombination, intervalInputCombination,
        Finsupp.linearCombination_single, real_inner_smul_left, inner_smul_right,
        predictableIntervalIntegralLp_inner hB ℱ hBadp hind]

lemma intervalCombinations_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x : PredictableInterval ℱ P →₀ ℝ) :
    ‖intervalIntegralCombination hB ℱ hind x‖ = ‖intervalInputCombination ℱ P x‖ := by
  have h := intervalCombinations_inner hB ℱ hBadp hind x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg (intervalIntegralCombination hB ℱ hind x),
    norm_nonneg (intervalInputCombination ℱ P x)]

lemma intervalIntegralCombination_eq_of_input_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x y : PredictableInterval ℱ P →₀ ℝ)
    (hxy : intervalInputCombination ℱ P x = intervalInputCombination ℱ P y) :
    intervalIntegralCombination hB ℱ hind x = intervalIntegralCombination hB ℱ hind y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← map_sub, intervalCombinations_norm hB ℱ hBadp hind, map_sub, hxy, sub_self, norm_zero]

set_option backward.isDefEq.respectTransparency false in
lemma linearCombination_toLp_coeFn {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ι → α → ℝ) (hF : ∀ i, MemLp (F i) 2 μ) (x : ι →₀ ℝ) :
    (Finsupp.linearCombination ℝ (fun i => (hF i).toLp (F i)) x : α →₂[μ] ℝ) =ᵐ[μ]
      Finsupp.linearCombination ℝ F x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact Lp.coeFn_zero ℝ 2 μ
  | add u v hu hv =>
    simp only [map_add]
    exact (Lp.coeFn_add _ _).trans (hu.add hv)
  | single q c =>
    simp only [Finsupp.linearCombination_single]
    filter_upwards [Lp.coeFn_smul c ((hF q).toLp (F q)), (hF q).coeFn_toLp] with z hz hq
    simpa only [Pi.smul_apply, hq] using hz

lemma intervalInputCombination_coeFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : PredictableInterval ℱ P →₀ ℝ) :
    (intervalInputCombination ℱ P x : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      intervalInputFunctionCombination ℱ P x :=
  linearCombination_toLp_coeFn predictableIntervalFunction predictableIntervalFunction_memLp_two x

set_option backward.isDefEq.respectTransparency false in
lemma intervalIntegralCombination_coeFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x : PredictableInterval ℱ P →₀ ℝ) :
    (intervalIntegralCombination hB ℱ hind x : Ω → ℝ) =ᵐ[P]
      intervalIntegralFunctionCombination B ℱ P x := by
  let F : PredictableInterval ℱ P → Ω → ℝ := fun q ω =>
    q.coefficient ω * (B q.stop ω - B q.start ω)
  have hF (q : PredictableInterval ℱ P) : MemLp (F q) 2 P :=
    predictable_brownian_step_memLp_two hB ℱ q.start q.stop q.coefficient
      q.measurable q.squareIntegrable (hind q.start q.stop q.ordered)
  change (Finsupp.linearCombination ℝ (fun q => (hF q).toLp (F q)) x : Ω →₂[P] ℝ) =ᵐ[P]
    Finsupp.linearCombination ℝ F x
  exact linearCombination_toLp_coeFn F hF x

lemma intervalIntegralFunctionCombination_ae_eq_of_input_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x y : PredictableInterval ℱ P →₀ ℝ)
    (hxy : intervalInputFunctionCombination ℱ P x =ᵐ[volume.prod P]
      intervalInputFunctionCombination ℱ P y) :
    intervalIntegralFunctionCombination B ℱ P x =ᵐ[P] intervalIntegralFunctionCombination B ℱ P y := by
  have hclass : intervalInputCombination ℱ P x = intervalInputCombination ℱ P y :=
    Lp.ext ((intervalInputCombination_coeFn ℱ P x).trans
      (hxy.trans (intervalInputCombination_coeFn ℱ P y).symm))
  have hJ := intervalIntegralCombination_eq_of_input_eq hB ℱ hBadp hind x y hclass
  have hx := intervalIntegralCombination_coeFn hB ℱ hind x
  rw [hJ] at hx
  exact hx.symm.trans (intervalIntegralCombination_coeFn hB ℱ hind y)

end LaguerreGeneral.Internal
