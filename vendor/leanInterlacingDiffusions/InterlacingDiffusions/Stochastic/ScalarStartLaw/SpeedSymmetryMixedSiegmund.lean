module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedThreshold
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactSiegmund

/-! Siegmund duality through all times for the actual conservative compact
mixed diffusions. The reflecting and absorbing endpoints are exchanged. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions.Stochastic

private theorem mixed_measureReal_set_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) {D : Set ℝ} (hD : MeasurableSet D) :
    Measurable (fun t : ℝ => (Measure.map (X t.toNNReal) P).real D) := by
  obtain ⟨Y, _, hYm, hYX⟩ :=
    LinearTraceOccupation.exists_joint_measurable_continuous_modification X hXm hXc
  let U : ℝ × Ω → ℝ := fun q => Y q.1.toNNReal q.2
  have hU : Measurable U := hYm.measurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have he (t : ℝ) : Measure.map (X t.toNNReal) P = Measure.map (Y t.toNNReal) P :=
    Measure.map_congr (hYX.mono fun _ hω => (hω t.toNNReal).symm)
  have hEq (t : ℝ) : (Measure.map (X t.toNNReal) P).real D =
      (P (Prod.mk t ⁻¹' (U ⁻¹' D))).toReal := by
    have hYt : Measurable (Y t.toNNReal) := hYm.measurable.comp measurable_prodMk_left
    rw [he t, measureReal_def, Measure.map_apply hYt hD]
    rfl
  simp_rw [hEq]
  exact (measurable_measure_prodMk_left (ν := P) (hD.preimage hU)).ennreal_toReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c : ℝ}
  (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)

/-- The actual compact mixed CDFs satisfy Siegmund duality at every time
and every pair of interior starting and threshold positions. -/
theorem compact_mixed_siegmund (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) I A l y u C c)
    (t : ℝ≥0) :
    (Measure.map ((F ⟨x, Ioo_subset_Icc_self hx⟩).mixedPath true t) P).real (Iic y) =
      (Measure.map (G.mixedPath false t) P).real (Ici x) := by
  let H := F ⟨x, Ioo_subset_Icc_self hx⟩
  have hcI : c ∈ I := hseg (Ioo_subset_Icc_self hc)
  have hSmall : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hSmall.trans hseg
  have hl : l ∈ I := hI ⟨le_rfl,hlu.le⟩
  have hu : u ∈ I := hI ⟨hlu.le,le_rfl⟩
  let X := H.mixedPath true
  let Y := G.mixedPath false
  by_cases ht : 0 < t
  · have hsX := R.scalePrimitive_strictMonoOn hcI (by norm_num : (0 : ℝ) < 1) hl hu hlu
    have hsY := R.dual.scalePrimitive_strictMonoOn hcI (by norm_num : (0 : ℝ) < 1) hl hu hlu
    obtain ⟨X₀,hX₀m,hX₀⟩ := H.exists_mixedPath_measurable_version hsX true
    obtain ⟨Y₀,hY₀m,hY₀⟩ := G.exists_mixedPath_measurable_version hsY false
    let U (s : ℝ) := (Measure.map (X s.toNNReal) P).real (Iic y)
    let V (s : ℝ) := (Measure.map (Y s.toNNReal) P).real (Ici x)
    have hXc := (H.mixedPath_regular R hcI hAl hlu huC hseg true).mono fun _ h => h.1
    have hYc := (G.mixedPath_regular R.dual hcI hAl hlu huC hseg false).mono fun _ h => h.1
    have hVersion (Z Z₀ : ℝ≥0 → Ω → ℝ) (hZ₀m : ∀ t, StronglyMeasurable (Z₀ t))
        (hZc : ∀ᵐ ω ∂P, Continuous (Z · ω))
        (hZ₀ : ∀ᵐ ω ∂P, ∀ t, Z₀ t ω = Z t ω) {D : Set ℝ} (hD : MeasurableSet D) :
        (∀ t, AEMeasurable (Z t) P) ∧ Measurable (fun s : ℝ => (Measure.map (Z s.toNNReal) P).real D) := by
      have hZ₀c : ∀ᵐ ω ∂P, Continuous (Z₀ · ω) := by
        filter_upwards [hZc,hZ₀] with ω hc he
        rw [show (Z₀ · ω) = (Z · ω) from funext he]
        exact hc
      have hmap (s : ℝ) : Measure.map (Z s.toNNReal) P = Measure.map (Z₀ s.toNNReal) P :=
        Measure.map_congr (hZ₀.mono fun _ he => (he s.toNNReal).symm)
      refine ⟨fun s => (hZ₀m s).aemeasurable.congr (hZ₀.mono fun _ he => he s), ?_⟩
      simp_rw [hmap]
      exact mixed_measureReal_set_measurable Z₀ hZ₀m hZ₀c hD
    obtain ⟨hXm,hU⟩ := hVersion X X₀ hX₀m hXc hX₀ measurableSet_Iic (D := Iic y)
    obtain ⟨hYm,hV⟩ := hVersion Y Y₀ hY₀m hYc hY₀ measurableSet_Ici (D := Ici x)
    have hBnd (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ s, AEMeasurable (Z s) P)
        (D : Set ℝ) (s : ℝ) : 0 ≤ (Measure.map (Z s.toNNReal) P).real D ∧
          (Measure.map (Z s.toNNReal) P).real D ≤ 1 := by
      let : IsProbabilityMeasure (Measure.map (Z s.toNNReal) P) :=
        (Measure.isProbabilityMeasure_map_iff (hZm _)).mpr inferInstance
      exact ⟨ENNReal.toReal_nonneg, by
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
    have hTime : (0 : ℝ) < (t : ℝ) := ht
    have hUR : ContinuousAt U (t : ℝ) :=
      measureReal_map_continuousAt_of_frontier_null measurableSet_Iic
        (fun s => hXm s.toNNReal) (hXc.mono fun _ h => (h.comp continuous_real_toNNReal).continuousAt)
        (measure_mono_null (frontier_Iic_subset _) (H.mixedPath_fixedTime_singleton_zero R hcI hAl hlu
          huC hseg true (Real.toNNReal_pos.mpr hTime) hy))
    have hVR : ContinuousAt V (t : ℝ) :=
      measureReal_map_continuousAt_of_frontier_null measurableSet_Ici
        (fun s => hYm s.toNNReal) (hYc.mono fun _ h => (h.comp continuous_real_toNNReal).continuousAt)
        (measure_mono_null (frontier_Ici_subset _) (G.mixedPath_fixedTime_singleton_zero R.dual hcI hAl hlu
          huC hseg false (Real.toNNReal_pos.mpr hTime) hx))
    have hEq (n : ℕ) :
        (∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * U s) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * V s := by
      have hRate : 0 < (n : ℝ) + 1 := by positivity
      have he := compact_mixed_resolvent_cdf F R hc hAl hlu huC hseg
        hy.1 hy.2 G hRate hx
      change (compactMixedResolventMeasure F R hcI hAl hlu huC hseg hRate x).real (Iic y) =
        (G.mixedResolventLaw R.dual hcI hAl hlu huC hseg false hRate).law.real (Ici x) at he
      rw [compactMixedResolventMeasure, dite_eq_left (Ioo_subset_Icc_self hx)] at he
      exact (((H.mixedResolventLaw R hcI hAl hlu huC hseg true hRate).laplace (Iic y)
        measurableSet_Iic).symm.trans he).trans
          ((G.mixedResolventLaw R.dual hcI hAl hlu huC hseg false hRate).laplace (Ici x) measurableSet_Ici)
    have h := eq_of_positive_laplace_moments hU hV (hBnd X hXm (Iic y)) (hBnd Y hYm (Ici x))
      hEq hTime (hUR.tendsto.mono_left nhdsWithin_le_nhds) (hVR.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [U,V,Real.toNNReal_coe] using h
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    change (Measure.map (X 0) P).real (Iic y) = (Measure.map (Y 0) P).real (Ici x)
    have hX₀ : X 0 = fun _ => x := by
      funext ω
      have hClock : H.mixedClock true 0 ω = 0 := le_antisymm (H.mixedClock_le true 0 ω) bot_le
      change H.path (H.mixedClock true 0 ω) ω = x
      rw [hClock]
      exact H.path_initial R hcI hseg (hSmall (Ioo_subset_Icc_self hx)) ω
    have hY₀ : Y 0 = fun _ => y := by
      funext ω
      have hClock : G.mixedClock false 0 ω = 0 := le_antisymm (G.mixedClock_le false 0 ω) bot_le
      change G.path (G.mixedClock false 0 ω) ω = y
      rw [hClock]
      exact G.path_initial R.dual hcI hseg (hSmall (Ioo_subset_Icc_self hy)) ω
    rw [hX₀, hY₀, Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]
    rw [measureReal_def, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Ici]
    by_cases hxy : x ≤ y
    · rw [indicator_of_mem (show x ∈ Iic y from hxy), indicator_of_mem (show y ∈ Ici x from hxy)]
      rfl
    · rw [indicator_of_notMem (show x ∉ Iic y from hxy),
        indicator_of_notMem (show y ∉ Ici x from hxy)]

/-- Exact source regularity constructs both actual mixed compact diffusions
on the supplied Brownian basis and proves their Siegmund relation. -/
theorem exists_compact_mixed_siegmund_of_regular
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ Ioo A C)
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) :
    ∃ (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
      (G : ∀ y : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a
        (fun z => deriv a z - b z) I A l y.val u C c),
      ∀ (x y : Ioo l u) (t : ℝ≥0),
        (Measure.map ((F ⟨x.val,Ioo_subset_Icc_self x.property⟩).mixedPath true t) P).real (Iic y.val) =
          (Measure.map ((G ⟨y.val,Ioo_subset_Icc_self y.property⟩).mixedPath false t) P).real (Ici x.val) := by
  let F (x : Icc l u) :=
    (exists_compact_reflectedScaleFamily_of_regular hB ℱ hBa hind hnull R
      (hseg (Ioo_subset_Icc_self hc)) hAl hlu huC hseg x.property).some
  let G (y : Icc l u) :=
    (exists_compact_reflectedScaleFamily_of_regular hB ℱ hBa hind hnull R.dual
      (hseg (Ioo_subset_Icc_self hc)) hAl hlu huC hseg y.property).some
  exact ⟨F, G, fun x y t =>
    compact_mixed_siegmund F R hc hAl hlu huC hseg x.property y.property
      (G ⟨y.val,Ioo_subset_Icc_self y.property⟩) t⟩

end InterlacingDiffusions.Stochastic
