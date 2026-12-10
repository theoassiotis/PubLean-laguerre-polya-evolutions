module

public import LaguerreEvolution.Internal.FiniteItoRepresentation
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-! The actual terminal Itô isometry on the product-L² closure of elementary
predictable integrands, relative to a given filtered Brownian driver. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory InnerProductSpace

namespace LaguerreGeneral.Internal

noncomputable def predictableL2Closure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    Submodule ℝ ((ℝ × Ω) →₂[volume.prod P] ℝ) :=
  (LinearMap.range (intervalInputCombination ℱ P)).topologicalClosure

lemma predictableL2Closure_isClosed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsClosed (predictableL2Closure ℱ P : Set ((ℝ × Ω) →₂[volume.prod P] ℝ)) :=
  Submodule.isClosed_topologicalClosure _

lemma predictableL2Closure_isComplete {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsComplete (predictableL2Closure ℱ P : Set ((ℝ × Ω) →₂[volume.prod P] ℝ)) :=
  (predictableL2Closure_isClosed ℱ P).isComplete

noncomputable def intervalInputInClosure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] predictableL2Closure ℱ P :=
  (Submodule.inclusion (Submodule.le_topologicalClosure (LinearMap.range (intervalInputCombination ℱ P)))).comp
    (intervalInputCombination ℱ P).rangeRestrict

lemma intervalInputInClosure_val {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : PredictableInterval ℱ P →₀ ℝ) :
    (intervalInputInClosure ℱ P x).val = intervalInputCombination ℱ P x := rfl

lemma intervalInputInClosure_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : PredictableInterval ℱ P →₀ ℝ) :
    ‖intervalInputInClosure ℱ P x‖ = ‖intervalInputCombination ℱ P x‖ := rfl

set_option backward.isDefEq.respectTransparency false in
lemma intervalInputInClosure_denseRange {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] :
    DenseRange (intervalInputInClosure ℱ P) := by
  let R := LinearMap.range (intervalInputCombination ℱ P)
  have hi : DenseRange (Submodule.inclusion (Submodule.le_topologicalClosure R)) := by
    change DenseRange (Set.inclusion (Submodule.le_topologicalClosure R))
    apply (denseRange_inclusion_iff _).mpr
    intro x hx
    exact hx
  have heq : Set.range (intervalInputInClosure ℱ P) =
      Set.range (Submodule.inclusion (Submodule.le_topologicalClosure R)) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨intervalInputCombination ℱ P u, ⟨u, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨u, hu⟩ := hy
      exact ⟨u, Subtype.ext hu⟩
  change Dense (Set.range (intervalInputInClosure ℱ P))
  rw [heq]
  exact hi

noncomputable def itoTerminalIsometry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    predictableL2Closure ℱ P →ₗᵢ[ℝ] (Ω →₂[P] ℝ) :=
  (intervalIntegralCombination hB ℱ hind).extendOfIsometry
    (e := intervalInputInClosure ℱ P) (intervalInputInClosure_denseRange ℱ P)
    (fun x => (intervalCombinations_norm hB ℱ hBadp hind x).trans
      (intervalInputInClosure_norm ℱ P x).symm)

lemma itoTerminalIsometry_on_finite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (x : PredictableInterval ℱ P →₀ ℝ) :
    itoTerminalIsometry hB ℱ hBadp hind (intervalInputInClosure ℱ P x) =
      intervalIntegralCombination hB ℱ hind x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

lemma itoTerminalIsometry_on_elementary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (q : PredictableInterval ℱ P) :
    itoTerminalIsometry hB ℱ hBadp hind (intervalInputInClosure ℱ P (Finsupp.single q 1)) =
      predictableIntervalIntegralLp hB ℱ hind q := by
  rw [itoTerminalIsometry_on_finite]
  simp only [intervalIntegralCombination, Finsupp.linearCombination_single, one_smul]

lemma itoTerminalIsometry_norm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (H : predictableL2Closure ℱ P) :
    ‖itoTerminalIsometry hB ℱ hBadp hind H‖ = ‖H‖ :=
  (itoTerminalIsometry hB ℱ hBadp hind).norm_map H

lemma itoTerminalIsometry_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (J : predictableL2Closure ℱ P →ₗᵢ[ℝ] (Ω →₂[P] ℝ))
    (hJ : J.toLinearMap.comp (intervalInputInClosure ℱ P) = intervalIntegralCombination hB ℱ hind) :
    J = itoTerminalIsometry hB ℱ hBadp hind := by
  exact (LinearMap.extendOfIsometry_unique _ _ _ J hJ).symm

lemma itoTerminalIsometry_unique_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (J : predictableL2Closure ℱ P →L[ℝ] (Ω →₂[P] ℝ))
    (hJ : ∀ x, J (intervalInputInClosure ℱ P x) = intervalIntegralCombination hB ℱ hind x) :
    J = (itoTerminalIsometry hB ℱ hBadp hind).toContinuousLinearMap := by
  have heq : (J : predictableL2Closure ℱ P → Ω →₂[P] ℝ) = itoTerminalIsometry hB ℱ hBadp hind :=
    (intervalInputInClosure_denseRange ℱ P).equalizer J.continuous
      (itoTerminalIsometry hB ℱ hBadp hind).continuous (by
        funext x
        exact (hJ x).trans (itoTerminalIsometry_on_finite hB ℱ hBadp hind x).symm)
  apply ContinuousLinearMap.ext
  intro H
  exact congrFun heq H

lemma exists_unique_itoTerminalMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    ∃! J : predictableL2Closure ℱ P →L[ℝ] (Ω →₂[P] ℝ),
      ∀ x, J (intervalInputInClosure ℱ P x) = intervalIntegralCombination hB ℱ hind x := by
  exact ⟨(itoTerminalIsometry hB ℱ hBadp hind).toContinuousLinearMap,
    itoTerminalIsometry_on_finite hB ℱ hBadp hind,
    fun J hJ => itoTerminalIsometry_unique_continuous hB ℱ hBadp hind J hJ⟩

lemma itoTerminalIsometry_tendsto {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (l : Filter α) (u : α → predictableL2Closure ℱ P) (H : predictableL2Closure ℱ P)
    (hu : Filter.Tendsto u l (nhds H)) :
    Filter.Tendsto (fun a => itoTerminalIsometry hB ℱ hBadp hind (u a)) l
      (nhds (itoTerminalIsometry hB ℱ hBadp hind H)) :=
  ((itoTerminalIsometry hB ℱ hBadp hind).continuous.tendsto H).comp hu

lemma realL2_norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α →₂[μ] ℝ) : ‖f‖ ^ 2 = ∫ z, (f z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp only [RCLike.inner_apply, conj_trivial, pow_two]

lemma itoTerminalIsometry_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (H : predictableL2Closure ℱ P) :
    (∫ ω, (itoTerminalIsometry hB ℱ hBadp hind H ω) ^ 2 ∂P) =
      ∫ z, (H.val z) ^ 2 ∂volume.prod P := by
  rw [← realL2_norm_sq_integral, ← realL2_norm_sq_integral]
  exact congrArg (fun r : ℝ => r ^ 2) (itoTerminalIsometry_norm hB ℱ hBadp hind H)

end LaguerreGeneral.Internal
