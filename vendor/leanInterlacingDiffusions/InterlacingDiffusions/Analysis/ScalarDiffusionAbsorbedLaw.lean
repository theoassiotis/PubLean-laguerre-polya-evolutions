module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedPath
public import InterlacingDiffusions.Stochastic.ScalarInteriorAtomlessness

/-! Full scalar laws on the extended real line, with endpoint atoms retained
and the exact strict-survival marginal recovered on the open interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- The full scalar marginal preserves the absorbed endpoint mass. -/
def absorbedLaw (t : ℝ≥0) : Measure EReal := Measure.map (F.absorbedPath t) P

theorem absorbedLaw_probability (t : ℝ≥0) : IsProbabilityMeasure (F.absorbedLaw t) := by
  unfold absorbedLaw
  infer_instance

/-- The exact EReal law restricted to a Borel subset of the open real interval
equals the killed scalar law evaluated on that same set. -/
theorem absorbedLaw_apply_interior
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ I) :
    F.absorbedLaw t (Real.toEReal '' A) = F.killedLaw t A := by
  have hm : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  have hp := ((F.path_adapted t).mono (ℱ.le t)).measurable
  rw [absorbedLaw, Measure.map_apply hm (EReal.measurableEmbedding_coe.measurableSet_image' hA),
    killedLaw, Measure.map_apply hp hA, Measure.restrict_apply (hp hA)]
  apply measure_congr
  filter_upwards [F.finite_lifetime_endpoint_boundary hnull R] with ω hω
  apply propext
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · change F.absorbedPath t ω ∈ Real.toEReal '' A ↔
      F.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < F.lifetime ω
    rw [absorbedPath, ite_eq_left ht, and_iff_left ht]
    exact EReal.measurableEmbedding_coe.injective.mem_set_image
  · change F.absorbedPath t ω ∈ Real.toEReal '' A ↔
      F.path t ω ∈ A ∧ (t : WithTop ℝ≥0) < F.lifetime ω
    have hτ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht)
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hτ
    rw [absorbedPath, ite_eq_right ht]
    constructor
    · intro h
      exact ((hω L hL.symm).2 (image_mono hAI h)).elim
    · intro h
      exact (ht h.2).elim

/-- Each positive-time full absorbed law has zero mass at every interior
singleton. The statement allows atoms at the physical endpoints. -/
theorem absorbedLaw_singleton_interior
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {t : ℝ≥0} (ht : 0 < t) {y : ℝ} (hy : y ∈ I) :
    F.absorbedLaw t {(y : EReal)} = 0 := by
  have hh := F.absorbedLaw_apply_interior R hnull t (measurableSet_singleton y)
    (singleton_subset_iff.mpr hy)
  rw [image_singleton, F.killedLaw_singleton_of_regular R ht y] at hh
  exact hh

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
