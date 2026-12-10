module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeLimit

/-! EReal threshold bounds for the actual absorbing endpoint law and
the compact prefixes used in its approximation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Lower endpoint of the physical state interval, permitting −∞. -/
def scalarAbsorbingLower (I : Set ℝ) : EReal := sInf (Real.toEReal '' I)

/-- Upper endpoint of the physical state interval, permitting +∞. -/
def scalarAbsorbingUpper (I : Set ℝ) : EReal := sSup (Real.toEReal '' I)

theorem coe_mem_scalarAbsorbingBounds {I : Set ℝ} {y : ℝ} (hy : y ∈ I) :
    (y : EReal) ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) :=
  ⟨sInf_le (mem_image_of_mem Real.toEReal hy),le_sSup (mem_image_of_mem Real.toEReal hy)⟩

theorem scalarAbsorbingLower_lt_coe {I : Set ℝ} (hOpen : IsOpen I) {y : ℝ} (hy : y ∈ I) :
    scalarAbsorbingLower I < (y : EReal) := by
  obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin hOpen hy
  exact (coe_mem_scalarAbsorbingBounds (hI (left_mem_Icc.mpr (hl.trans hu).le))).1.trans_lt
    (EReal.coe_lt_coe hl)

theorem mem_coe_image_of_scalarAbsorbingBounds {I : Set ℝ} (hOrd : OrdConnected I)
    {v : EReal} (hl : scalarAbsorbingLower I < v) (hu : v < scalarAbsorbingUpper I) :
    v ∈ Real.toEReal '' I := by
  obtain ⟨a,⟨y,hy,rfl⟩,hyl⟩ := sInf_lt_iff.mp hl
  obtain ⟨b,⟨z,hz,rfl⟩,hzu⟩ := lt_sSup_iff.mp hu
  have he : (v.toReal : EReal) = v :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hzu.le)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hyl.le)
  refine ⟨v.toReal,hOrd.out hy hz ⟨?_,?_⟩,he⟩
  · exact EReal.coe_le_coe_iff.mp (he ▸ hyl.le)
  · exact EReal.coe_le_coe_iff.mp (he ▸ hzu.le)

/-- The lower compact cutoffs approach the actual lower endpoint from above,
in EReal even when the interval is unbounded below. -/
theorem scalarInteriorExhaustion_lower_tendsto {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) :
    Tendsto (fun k => (E.lower k : EReal)) atTop (𝓝 (scalarAbsorbingLower I)) := by
  have hLo (k : ℕ) : E.lower k ∈ I := E.inside k
    (left_mem_Icc.mpr ((E.lower_initial k).trans (E.upper_initial k)).le)
  have he : (⨅ k, (E.lower k : EReal)) = scalarAbsorbingLower I := by
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨k,hk⟩ := E.covers y hy
      exact (iInf_le _ k).trans (EReal.coe_le_coe hk.1.le)
    · exact le_iInf fun k => (coe_mem_scalarAbsorbingBounds (hLo k)).1
  rw [← he]
  exact tendsto_atTop_iInf fun _ _ h => EReal.coe_le_coe (E.lower_antitone h)

namespace ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem compactAbsorbedObservation_mem_scalarAbsorbingBounds (k : ℕ) (t : ℝ≥0) (ω : Ω) :
    (F.compactAbsorbedObservation k t ω : EReal) ∈
      Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
  apply coe_mem_scalarAbsorbingBounds
  apply E.inside k
  let S := F.prefix_data k
  have hL : S.path 0 ω ∈ Ioo (E.lower k) (E.upper k) := by
    rw [S.initial]
    exact ⟨E.lower_initial k,E.upper_initial k⟩
  exact scalarInteriorExit_bounds S.path (E.lower k) (E.upper k) (scalarInteriorHorizon k) ω
    (S.continuous_path ω) (scalarInteriorHorizon_pos k) hL.1 hL.2 (min_le_left _ _)

/-- Alive paths and finite lifetime traces both stay in the corresponding
closed physical interval of EReal. -/
theorem absorbedPath_mem_scalarAbsorbingBounds
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, F.absorbedPath t ω ∈ Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
  have hClosure : closure (Real.toEReal '' I) ⊆
      Icc (scalarAbsorbingLower I) (scalarAbsorbingUpper I) := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨y,hy,rfl⟩
    exact coe_mem_scalarAbsorbingBounds hy
  filter_upwards [F.path_mem_before_lifetime,F.finite_lifetime_endpoint_boundary hnull R] with ω hPath hTrace
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · rw [absorbedPath,ite_eq_left ht]
    exact coe_mem_scalarAbsorbingBounds (hPath t ht)
  · rw [absorbedPath,ite_eq_right ht]
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
    exact hClosure (hTrace L hL.symm).1

theorem absorbedLaw_singleton_of_lt_lower
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) {v : EReal} (hv : v < scalarAbsorbingLower I) :
    F.absorbedLaw t {v} = 0 := by
  have hX : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  rw [absorbedLaw,Measure.map_apply hX (measurableSet_singleton v)]
  have hs : ∀ᵐ ω ∂P, F.absorbedPath t ω ≠ v := by
    filter_upwards [F.absorbedPath_mem_scalarAbsorbingBounds R hnull t] with ω hω
    intro hn
    exact (not_le_of_gt hv) (hn ▸ hω.1)
  simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using ae_iff.mp hs

theorem absorbedLaw_Iic_eq_one_of_upper_le
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) {v : EReal} (hv : scalarAbsorbingUpper I ≤ v) :
    F.absorbedLaw t (Iic v) = 1 := by
  have hX : Measurable (F.absorbedPath t) := F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  rw [absorbedLaw,Measure.map_apply hX measurableSet_Iic,← measure_univ (μ := P)]
  apply measure_congr
  filter_upwards [F.absorbedPath_mem_scalarAbsorbingBounds R hnull t] with ω hω
  exact propext (iff_of_true (hω.2.trans hv) (mem_univ _))

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
