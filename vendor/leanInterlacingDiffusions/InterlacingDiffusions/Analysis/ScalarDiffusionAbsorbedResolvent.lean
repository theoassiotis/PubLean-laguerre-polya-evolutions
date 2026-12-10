module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw
public import InterlacingDiffusions.Analysis.SiegmundFullPathLaw
public import InterlacingDiffusions.Stochastic.InteriorLifetimeResolventLaw

/-! The full absorbed path resolvent restricts exactly to the actual
strict-survival resolvent on the real interior. This supplies the interior
density interface while preserving endpoint atoms in the full law. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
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

/-- The restriction of the actual full resolvent to the open interval is
the pushed-forward discounted strict-survival occupation measure. -/
theorem absorbedPathResolvent_restrict_interior
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (rate : ℝ) :
    (scalarPathResolvent P (fun t : ℝ => F.absorbedPath t.toNNReal) rate).restrict
      (Real.toEReal '' I) =
      Measure.map Real.toEReal (scalarDiscountedLifetimeMeasure P F.path F.lifetime rate) := by
  let X : ℝ → Ω → EReal := fun t => F.absorbedPath t.toNNReal
  have hM : Measurable (uncurry X) := F.absorbedPath_jointlyMeasurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hI := EReal.measurableEmbedding_coe.measurableSet_image' R.isOpen.measurableSet
  change (scalarPathResolvent P X rate).restrict (Real.toEReal '' I) = _
  apply Measure.ext
  intro S hS
  let A := (Real.toEReal ⁻¹' S) ∩ I
  have hA : MeasurableSet A := (EReal.measurableEmbedding_coe.measurable hS).inter R.isOpen.measurableSet
  have hImage : Real.toEReal '' A = S ∩ (Real.toEReal '' I) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.1,⟨y,hy.2,rfl⟩⟩
    · rintro ⟨hz,y,hy,rfl⟩
      exact ⟨y,⟨hz,hy⟩,rfl⟩
  rw [Measure.restrict_apply hS, scalarPathResolvent, Measure.map_apply hM (hS.inter hI),
    Measure.prod_apply ((hS.inter hI).preimage hM),
    Measure.map_apply EReal.measurableEmbedding_coe.measurable hS]
  have hKilled (t : ℝ≥0) : F.killedLaw t (Real.toEReal ⁻¹' S) = F.killedLaw t A := by
    have hm := ((F.path_adapted t).mono (ℱ.le t)).measurable
    rw [killedLaw, Measure.map_apply hm (hS.preimage EReal.measurableEmbedding_coe.measurable),
      Measure.map_apply hm hA, Measure.restrict_apply (hm (hS.preimage EReal.measurableEmbedding_coe.measurable)),
      Measure.restrict_apply (hm hA)]
    apply measure_congr
    filter_upwards [F.path_mem_before_lifetime] with ω hω
    apply propext
    constructor
    · exact fun h => ⟨⟨h.1,hω t h.2⟩,h.2⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [F.lifetime_resolvent_apply (hS.preimage EReal.measurableEmbedding_coe.measurable) rate]
  apply lintegral_congr
  intro t
  rw [hKilled, ← F.absorbedLaw_apply_interior R hnull t.toNNReal hA inter_subset_right, hImage, absorbedLaw]
  exact (Measure.map_apply (hM.comp measurable_prodMk_left) (hS.inter hI)).symm

/-- A genuine nonnegative interior density of the full scalar resolvent.
This is the exact restricted density shape in the Appendix consumer. -/
theorem exists_absorbedPathResolvent_interior_density
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {rate : ℝ} (hRate : 0 < rate) :
    ∃ d : ℝ → ℝ, Measurable d ∧ Integrable d volume ∧ (∀ y, 0 ≤ d y) ∧
      (scalarPathResolvent P (fun t : ℝ => F.absorbedPath t.toNNReal) rate).restrict
        (Real.toEReal '' I) = erealInteriorDensity I d := by
  obtain ⟨d,hd,hi,hn,he⟩ := F.exists_lifetime_resolvent_density R hnull hRate
  refine ⟨d,hd,hi,hn,?_⟩
  let μ := scalarPathResolvent P (fun t : ℝ => F.absorbedPath t.toNNReal) rate
  have hI := EReal.measurableEmbedding_coe.measurableSet_image' R.isOpen.measurableSet
  have hFull : μ.restrict (Real.toEReal '' I) =
      Measure.map Real.toEReal (volume.withDensity (fun y => ENNReal.ofReal (d y))) :=
    (F.absorbedPathResolvent_restrict_interior R hnull rate).trans (congrArg _ he)
  have hRes := congrArg (fun ν : Measure EReal => ν.restrict (Real.toEReal '' I)) hFull
  simpa only [Measure.restrict_restrict hI, inter_self,
    Measure.restrict_map EReal.measurableEmbedding_coe.measurable hI,
    preimage_image_eq _ EReal.measurableEmbedding_coe.injective,
    restrict_withDensity R.isOpen.measurableSet, erealInteriorDensity] using hRes

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
