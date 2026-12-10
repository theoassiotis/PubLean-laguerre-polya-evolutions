module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedResolvent
public import InterlacingDiffusions.Stochastic.CompactExitScaleLyapunov

/-! The left exterior part of the full scalar resolvent vanishes at an
interior threshold when the lower physical end has infinite scale. -/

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

/-- The actual full marginal has no exterior mass to the left of any
interior threshold if the lower scale diverges to negative infinity. -/
theorem absorbedLaw_left_exterior_zero_of_infinite_scale
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k y : ℝ} (hc : c ∈ I) (hk : 0 < k) (hy : y ∈ I)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot)
    (t : ℝ≥0) : F.absorbedLaw t (Iic (y : EReal) \ (Real.toEReal '' I)) = 0 := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hS := (measurableSet_Iic : MeasurableSet (Iic (y : EReal))).diff
    (EReal.measurableEmbedding_coe.measurableSet_image' R.isOpen.measurableSet)
  have hM : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  rw [absorbedLaw, Measure.map_apply hM hS]
  refine le_antisymm ((measure_mono_ae ?_).trans_eq
    (F.lower_endpoint_measure_zero_of_infinite_scale hnull R hc hk hscale)) bot_le
  filter_upwards [F.path_mem_before_lifetime,F.finite_lifetime_endpoint_boundary hnull R]
    with ω hInside hBoundary hω
  change F.absorbedPath t ω ≤ (y : EReal) ∧ F.absorbedPath t ω ∉ Real.toEReal '' I at hω
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · exact (hω.2 ⟨F.path t ω,hInside t ht,(ite_eq_left ht).symm⟩).elim
  · have hτ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht)
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hτ
    rw [absorbedPath, ite_eq_right ht] at hω
    refine ⟨L,hL.symm,lt_of_not_ge fun hge => ?_⟩
    have hE := EReal.coe_toReal ((hω.1.trans_lt (EReal.coe_lt_top y)).ne)
      (((EReal.bot_lt_coe x).trans_le hge).ne')
    have hl : x ≤ (F.endpoint ω).toReal :=
      EReal.coe_le_coe_iff.mp (hE.symm ▸ hge)
    have hu : (F.endpoint ω).toReal ≤ y :=
      EReal.coe_le_coe_iff.mp (hE.symm ▸ hω.1)
    exact (hBoundary L hL.symm).2 ⟨_,R.ordConnected.out hx hy ⟨hl,hu⟩,hE⟩

/-- The actual exponentially discounted full law has zero left exterior
mass at an interior threshold under the lower infinite-scale condition. -/
theorem absorbedPathResolvent_left_exterior_zero_of_infinite_scale
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {c k y rate : ℝ} (hc : c ∈ I) (hk : 0 < k) (hy : y ∈ I)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot)
    (hRate : 0 < rate) :
    scalarPathResolvent P (fun t : ℝ => F.absorbedPath t.toNNReal) rate
      (Iic (y : EReal) \ (Real.toEReal '' I)) = 0 := by
  let X : ℝ → Ω → EReal := fun t => F.absorbedPath t.toNNReal
  let A := Iic (y : EReal) \ (Real.toEReal '' I)
  change scalarPathResolvent P X rate A = 0
  have hM : Measurable (uncurry X) := F.absorbedPath_jointlyMeasurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet A := (measurableSet_Iic : MeasurableSet (Iic (y : EReal))).diff
    (EReal.measurableEmbedding_coe.measurableSet_image' R.isOpen.measurableSet)
  let : IsFiniteMeasure (scalarPathResolvent P X rate) := scalarPathResolvent_isFinite P X hRate
  have hLaplace := measureReal_scalarPathResolvent_apply (P := P) X hM hS hRate
  have hZero (t : ℝ) : (Measure.map (X t) P).real A = 0 := by
    change (F.absorbedLaw t.toNNReal).real A = 0
    rw [measureReal_def,F.absorbedLaw_left_exterior_zero_of_infinite_scale R hnull hc hk hy hscale,ENNReal.toReal_zero]
  simp only [hZero,mul_zero,integral_zero] at hLaplace
  exact ((ENNReal.toReal_eq_zero_iff (scalarPathResolvent P X rate A)).mp hLaplace).resolve_right
    (measure_ne_top (scalarPathResolvent P X rate) A)

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
