module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangle
public import InterlacingDiffusions.Analysis.ScalarCDFMixedFlux

/-! Terminal derivatives use local differences of the full EReal CDF.
Finite and infinite endpoint mass is retained by a local monotone clipping. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def clipERealAt (l u : ℝ) (v : EReal) : ℝ :=
  (max (l : EReal) (min (u : EReal) v)).toReal

private theorem clipERealAt_measurable (l u : ℝ) : Measurable (clipERealAt l u) :=
  measurable_ereal_toReal.comp (measurable_const.max (measurable_const.min measurable_id))

private theorem coe_clipERealAt {l u : ℝ} (hlu : l ≤ u) (v : EReal) :
    (clipERealAt l u v : EReal) = max (l : EReal) (min (u : EReal) v) := by
  apply EReal.coe_toReal
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top u) (max_le (EReal.coe_le_coe hlu) (min_le_left _ _))
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot l) (le_max_left _ _)

private theorem clipERealAt_preimage_Iic {l u y : ℝ} (hy : y ∈ Ioo l u) :
    clipERealAt l u ⁻¹' Iic y = Iic (y : EReal) := by
  ext v
  change clipERealAt l u v ≤ y ↔ v ≤ (y : EReal)
  rw [← EReal.coe_le_coe_iff,coe_clipERealAt (hy.1.trans hy.2).le,max_le_iff,min_le_iff]
  simp only [EReal.coe_le_coe_iff,hy.1.le,not_le_of_gt hy.2,true_and,false_or]

private theorem clipERealAt_preimage_inside {l u : ℝ} (hlu : l ≤ u)
    {A : Set ℝ} (hA : A ⊆ Ioo l u) :
    clipERealAt l u ⁻¹' A = Real.toEReal '' A := by
  ext v
  constructor
  · intro hv
    have h : clipERealAt l u v ∈ Ioo l u := hA hv
    have hl := EReal.coe_lt_coe h.1
    have hu := EReal.coe_lt_coe h.2
    rw [coe_clipERealAt hlu,lt_max_iff,lt_min_iff] at hl
    rw [coe_clipERealAt hlu,max_lt_iff,min_lt_iff] at hu
    have hvL := (hl.resolve_left (lt_irrefl _)).2
    have hvU := hu.2.resolve_left (lt_irrefl _)
    refine ⟨clipERealAt l u v,hv,?_⟩
    rw [coe_clipERealAt hlu,min_eq_right hvU.le,max_eq_right hvL.le]
  · rintro ⟨z,hz,rfl⟩
    change clipERealAt l u (z : EReal) ∈ A
    have h : z ∈ Ioo l u := hA hz
    have he : clipERealAt l u (z : EReal) = z := by
      apply EReal.coe_injective
      rw [coe_clipERealAt hlu,min_eq_right (EReal.coe_le_coe h.2.le),
        max_eq_right (EReal.coe_le_coe h.1.le)]
    rwa [he]

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- Any continuous interior density of the actual killed transition law
differentiates the full absorbed terminal CDF at interior thresholds. The
derivative only uses interior increments and includes the original lower
atom in the undifferentiated CDF, even at a minus-infinite endpoint. -/
theorem hasDerivAt_absorbedRealCDF_terminal
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) (t : ℝ≥0) (p : ℝ → ℝ)
    (hdensity : F.kernel R (x,t) = volume.withDensity (fun z => ENNReal.ofReal (p z)))
    (hp : ContinuousOn p I) (hn : ∀ z ∈ I, 0 ≤ p z) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (F.absorbedRealCDF t x.val) (p y) y := by
  obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hy
  let J := Ioo l u
  let K := F.interior x
  let q := K.absorbedLaw t
  let μ := Measure.map (clipERealAt l u) q
  let : IsProbabilityMeasure q := K.absorbedLaw_probability t
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (clipERealAt_measurable l u).aemeasurable).2 inferInstance
  have hJI : J ⊆ I := Ioo_subset_Icc_self.trans hI
  have hRestrict : μ.restrict J = (K.killedLaw t).restrict J := by
    ext1 A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    change Measure.map (clipERealAt l u) q (A ∩ J) = K.killedLaw t (A ∩ J)
    have hAJ := hA.inter (measurableSet_Ioo (a := l) (b := u))
    rw [Measure.map_apply (clipERealAt_measurable l u) hAJ,
      clipERealAt_preimage_inside (hl.trans hu).le inter_subset_right]
    exact K.absorbedLaw_apply_interior R hnull t hAJ (inter_subset_right.trans hJI)
  have hd : μ.restrict J = (volume.restrict J).withDensity (fun z => ENNReal.ofReal (p z)) := by
    rw [hRestrict,← F.kernel_apply R,hdensity,restrict_withDensity measurableSet_Ioo]
  apply (hasDerivAt_measureReal_Iic_of_interior_density μ J isOpen_Ioo p hd
    (hp.mono hJI) (fun z hz => hn z (hJI hz)) ⟨hl,hu⟩).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ J from ⟨hl,hu⟩)] with z hz
  rw [F.absorbedRealCDF_apply x.property,Measure.real,Measure.real]
  change (q (Iic (z : EReal))).toReal = ((Measure.map (clipERealAt l u) q) (Iic z)).toReal
  rw [Measure.map_apply (clipERealAt_measurable l u) measurableSet_Iic,clipERealAt_preimage_Iic hz]

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
