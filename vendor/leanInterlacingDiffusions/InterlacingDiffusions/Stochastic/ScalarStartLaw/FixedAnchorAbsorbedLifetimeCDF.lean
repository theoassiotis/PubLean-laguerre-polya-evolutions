module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeThreshold
public import Mathlib.Topology.Instances.Matrix

/-! The coalescing CDF determinant bound for the actual absorbed scalar
lifetime, including its atoms at finite or infinite endpoints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- The inclusive CDF at the actual lower endpoint is exactly its atom,
including when the endpoint equals minus infinity. -/
theorem absorbedLaw_Iic_lower_eq_singleton
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) :
    F.absorbedLaw t (Iic (scalarAbsorbingLower I)) =
      F.absorbedLaw t {scalarAbsorbingLower I} := by
  have hX : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  rw [absorbedLaw,Measure.map_apply hX measurableSet_Iic,
    Measure.map_apply hX (measurableSet_singleton _)]
  apply measure_congr
  filter_upwards [F.absorbedPath_mem_scalarAbsorbingBounds R hnull t] with ω hω
  apply propext
  change F.absorbedPath t ω ≤ scalarAbsorbingLower I ↔ F.absorbedPath t ω = scalarAbsorbingLower I
  exact ⟨fun h => le_antisymm h hω.1,fun h => h.le⟩

/-- The actual compact stopped observations converge in CDF away from the
lower endpoint. The upper endpoint is included directly by support. At time
zero every compact observation and the lifetime path are the same start. -/
theorem compactAbsorbedObservation_cdf_tendsto
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) {v : EReal} (hv : v ≠ scalarAbsorbingLower I) :
    Tendsto (fun k => (Measure.map (fun ω => (F.compactAbsorbedObservation k t ω : EReal)) P).real
      (Iic v)) atTop (𝓝 ((F.absorbedLaw t).real (Iic v))) := by
  let Y (k : ℕ) (ω : Ω) : EReal := F.compactAbsorbedObservation k t ω
  have hY (k : ℕ) : Measurable (Y k) :=
    continuous_coe_real_ereal.measurable.comp (F.compactAbsorbedObservation_measurable k t)
  change Tendsto (fun k => (Measure.map (Y k) P).real (Iic v)) atTop (𝓝 ((F.absorbedLaw t).real (Iic v)))
  by_cases ht : t = 0
  · have hAll (k : ℕ) : Y k = fun _ => (x : EReal) := by
      funext ω
      simp only [Y,ht,compactAbsorbedObservation,min_eq_right zero_le,(F.prefix_data k).initial]
    have hInit : F.absorbedPath t = fun _ => (x : EReal) := by
      funext ω
      have hLife : ((0 : ℝ≥0) : WithTop ℝ≥0) < F.lifetime ω := by
        simpa only [WithTop.coe_zero] using F.lifetime_pos ω
      rw [ht,absorbedPath,ite_eq_left hLife,F.path_initial]
    simp only [hAll,absorbedLaw,hInit]
    exact tendsto_const_nhds
  by_cases hup : scalarAbsorbingUpper I ≤ v
  · have hAll (k : ℕ) : Measure.map (Y k) P (Iic v) = 1 := by
      rw [Measure.map_apply (hY k) measurableSet_Iic,← measure_univ (μ := P)]
      congr 1
      ext ω
      exact iff_of_true ((F.compactAbsorbedObservation_mem_scalarAbsorbingBounds k t ω).2.trans hup)
        (mem_univ _)
    simp only [Measure.real,hAll,F.absorbedLaw_Iic_eq_one_of_upper_le R hnull t hup]
    exact tendsto_const_nhds
  have hX : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left
  apply ScalarStartLaw.cdfMeasureReal_tendsto_of_ae hY hX (F.compactAbsorbedObservation_tendsto R hnull t)
  change F.absorbedLaw t {v} = 0
  rcases lt_or_gt_of_ne hv with hl | hl
  · exact F.absorbedLaw_singleton_of_lt_lower R hnull t hl
  · obtain ⟨y,hy,rfl⟩ := mem_coe_image_of_scalarAbsorbingBounds R.ordConnected hl (lt_of_not_ge hup)
    exact F.absorbedLaw_singleton_interior R hnull (pos_iff_ne_zero.mpr ht) hy

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem absorbedCDFDet_tendsto {n : ℕ} {μ : ℕ → Fin n → Measure EReal}
    {ν : Fin n → Measure EReal} {w : ℕ → Fin n → EReal} {v : Fin n → EReal}
    (h : ∀ i j, Tendsto (fun k => (μ k i).real (Iic (w k j))) atTop (𝓝 ((ν i).real (Iic (v j))))) :
    Tendsto (fun k => absorbedCDFDetOfLaws (μ k) (w k)) atTop (𝓝 (absorbedCDFDetOfLaws ν v)) := by
  let M (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (μ k i).real (Iic (w k j)) - if i < j then 1 else 0
  let L : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (ν i).real (Iic (v j)) - if i < j then 1 else 0
  have hM : Tendsto M atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).sub tendsto_const_nhds
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := by fun_prop
  exact (hc.tendsto L).comp hM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

private theorem absorbedCDFDet_mem_Icc_of_ne_lower
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {n : ℕ} (x : Fin n → I) (v : Fin n → EReal) (t : ℝ≥0)
    (hx : Monotone (fun i => (x i).val)) (hv : Monotone v)
    (hne : ∀ j, v j ≠ scalarAbsorbingLower I) :
    absorbedCDFDetOfLaws (fun i => (F.interior (x i)).absorbedLaw t) v ∈ Icc (0 : ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto
    (absorbedCDFDet_tendsto (μ := fun k i => F.compactAbsorbedObservationLaw (x i) k t)
      (w := fun _ => v) (fun i j =>
        (F.interior (x i)).compactAbsorbedObservation_cdf_tendsto R hnull t (hne j)))
  obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers t
  let N := max m (Finset.univ.sup (fun i => startingStage E (x i)))
  refine eventually_atTop.mpr ⟨N,fun k hk => ?_⟩
  have hstart (i : Fin n) : startingStage E (x i) ≤ k :=
    (Finset.le_sup (f := fun j => startingStage E (x j)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hk)
  have htime : t ≤ scalarInteriorHorizon k :=
    hm.le.trans (scalarInteriorHorizon_monotone ((le_max_left _ _).trans hk))
  exact F.compactAbsorbedObservationDet_mem_Icc R hc hnull x v hx hv hstart t htime

/-- For the actual full absorbed lifetime laws of source-regular diffusions,
the coalescing CDF determinant lies in [0,1] at every finite time and ordered
EReal threshold vector. Closed lower half-lines keep all endpoint atoms. -/
theorem absorbedCDFDet_mem_Icc
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {n : ℕ} (x : Fin n → I) (v : Fin n → EReal) (t : ℝ≥0)
    (hx : Monotone (fun i => (x i).val)) (hv : Monotone v) :
    absorbedCDFDetOfLaws (fun i => (F.interior (x i)).absorbedLaw t) v ∈ Icc (0 : ℝ) 1 := by
  let ell := scalarAbsorbingLower I
  let μ (i : Fin n) := (F.interior (x i)).absorbedLaw t
  let w (k : ℕ) (j : Fin n) : EReal :=
    if ell ≤ v j then max (v j) (E.lower k : EReal) else v j
  have hlo (k : ℕ) : ell < (E.lower k : EReal) :=
    scalarAbsorbingLower_lt_coe R.isOpen (E.inside k
      (left_mem_Icc.mpr ((E.lower_initial k).trans (E.upper_initial k)).le))
  have hge (k : ℕ) (j : Fin n) : v j ≤ w k j := by
    by_cases hj : ell ≤ v j
    · simpa only [w,ite_eq_left hj] using le_max_left (v j) (E.lower k : EReal)
    · simp only [w,ite_eq_right hj,le_refl]
  have hlim (j : Fin n) : Tendsto (fun k => w k j) atTop (𝓝 (v j)) := by
    by_cases hj : ell ≤ v j
    · simpa only [w,ite_eq_left hj,max_eq_left hj] using
        (tendsto_const_nhds.max (scalarInteriorExhaustion_lower_tendsto E) :
          Tendsto (fun k => max (v j) (E.lower k : EReal)) atTop (𝓝 (max (v j) ell)))
    · simpa only [w,ite_eq_right hj] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => v j) atTop (𝓝 (v j)))
  have hmono (k : ℕ) : Monotone (w k) := by
    intro i j hij
    by_cases hi : ell ≤ v i
    · have hj := hi.trans (hv hij)
      simp only [w,ite_eq_left hi,ite_eq_left hj]
      exact max_le_max_right _ (hv hij)
    · simpa only [w,ite_eq_right hi] using (hv hij).trans (hge k j)
  have hne (k : ℕ) (j : Fin n) : w k j ≠ ell := by
    by_cases hj : ell ≤ v j
    · simp only [w,ite_eq_left hj]
      exact ne_of_gt ((hlo k).trans_le (le_max_right _ _))
    · simp only [w,ite_eq_right hj]
      exact ne_of_lt (lt_of_not_ge hj)
  have hCDF (i j : Fin n) :
      Tendsto (fun k => (μ i).real (Iic (w k j))) atTop (𝓝 ((μ i).real (Iic (v j)))) := by
    let : IsProbabilityMeasure (μ i) := (F.interior (x i)).absorbedLaw_probability t
    exact cdfMeasureReal_tendsto_of_thresholds_above (μ i) (fun k => hge k j) (hlim j)
  exact isClosed_Icc.mem_of_tendsto
    (absorbedCDFDet_tendsto (μ := fun _ => μ) hCDF) (Eventually.of_forall fun k =>
      F.absorbedCDFDet_mem_Icc_of_ne_lower R hc hnull x (w k) t hx (hmono k) (hne k))

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
