module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactThreshold
public import InterlacingDiffusions.Analysis.LaplaceUniqueness
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedScaleAtomlessness

/-! The actual compact CDF identity in each positive-time slice follows
from the actual resolvent identity and fixed-time interior non-atomicity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem measurable_path_measureReal_set
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun t : ℝ => (Measure.map (X t.toNNReal) P).real A) := by
  obtain ⟨Y, _, hYm, hYX⟩ :=
    LinearTraceOccupation.exists_joint_measurable_continuous_modification X hXm hXc
  let U : ℝ × Ω → ℝ := fun q => Y q.1.toNNReal q.2
  have hU : Measurable U := hYm.measurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have he (t : ℝ) : Measure.map (X t.toNNReal) P = Measure.map (Y t.toNNReal) P :=
    Measure.map_congr (hYX.mono fun _ hω => (hω t.toNNReal).symm)
  have hEq (t : ℝ) : (Measure.map (X t.toNNReal) P).real A =
      (P (Prod.mk t ⁻¹' (U ⁻¹' A))).toReal := by
    have hYt : Measurable (Y t.toNNReal) := hYm.measurable.comp measurable_prodMk_left
    rw [he t, measureReal_def, Measure.map_apply hYt hA]
    rfl
  simp_rw [hEq]
  exact (measurable_measure_prodMk_left (ν := P) (hA.preimage hU)).ennreal_toReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c : ℝ}
  (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
  (R : ScalarDiffusionRegularOn a b I)

include R in
/-- The checked actual compact resolvent CDF identity gives the
finite-time Siegmund relation once the interior reflected threshold has
zero atom at each positive time. -/
theorem compact_reflected_absorbed_siegmund_of_noAtom
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (G : ScalarCompactHorizonFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) l u y)
    (hAtom : ∀ t : ℝ≥0, 0 < t → Measure.map ((F ⟨x, Ioo_subset_Icc_self hx⟩).path t) P {y} = 0)
    (t : ℝ≥0) :
    (Measure.map ((F ⟨x, Ioo_subset_Icc_self hx⟩).path t) P).real (Iic y) =
      (Measure.map (G.path t) P).real (Ici x) := by
  let X := F ⟨x, Ioo_subset_Icc_self hx⟩
  have hcI : c ∈ I := hseg (Ioo_subset_Icc_self hc)
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  by_cases ht : 0 < t
  · let U (s : ℝ) := (Measure.map (X.path s.toNNReal) P).real (Iic y)
    let V (s : ℝ) := (Measure.map (G.path s.toNNReal) P).real (Ici x)
    have hXm (s : ℝ≥0) : StronglyMeasurable (X.path s) := (X.path_adapted s).mono (ℱ.le s)
    have hYm (s : ℝ≥0) : StronglyMeasurable (G.path s) := (G.path_adapted s).mono (ℱ.le s)
    have hXc := (X.path_regular R hcI hAl hlu huC hseg).mono fun _ h => h.1
    have hYc := G.path_continuous R.dual hy.1 hy.2 hI
    have hU : Measurable U :=
      measurable_path_measureReal_set X.path hXm hXc measurableSet_Iic
    have hV : Measurable V :=
      measurable_path_measureReal_set G.path hYm hYc measurableSet_Ici
    have hBnd (Y : ℝ≥0 → Ω → ℝ) (hYm : ∀ s, StronglyMeasurable (Y s))
        (D : Set ℝ) (s : ℝ) : 0 ≤ (Measure.map (Y s.toNNReal) P).real D ∧
          (Measure.map (Y s.toNNReal) P).real D ≤ 1 := by
      let : IsProbabilityMeasure (Measure.map (Y s.toNNReal) P) :=
        (Measure.isProbabilityMeasure_map_iff (hYm _).aemeasurable).mpr inferInstance
      exact ⟨ENNReal.toReal_nonneg, by
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
    have hUR : ContinuousAt U (t : ℝ) :=
      measureReal_map_continuousAt_of_frontier_null measurableSet_Iic
        (fun s => (hXm s.toNNReal).aemeasurable)
        (hXc.mono fun _ h => (h.comp continuous_real_toNNReal).continuousAt)
        (measure_mono_null (frontier_Iic_subset _) (hAtom (t : ℝ).toNNReal (by simpa)))
    have hVR : ContinuousAt V (t : ℝ) :=
      G.absorbedLaw_Ici_continuousAt R.dual hy.1 hy.2 hI (show 0 < (t : ℝ) from ht) hx
    have hEq (n : ℕ) :
        (∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * U s) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * s) * V s := by
      have hRate : 0 < (n : ℝ) + 1 := by positivity
      have he := compact_reflected_absorbed_resolvent_cdf F R hc hAl hlu huC hseg
        hy.1 hy.2 G hRate hx
      change (compactReflectedResolventMeasure F R hcI hAl hlu huC hseg hRate x).real (Iic y) =
        (G.absorbedResolventLaw R.dual hy.1 hy.2 hI hRate).law.real (Ici x) at he
      rw [compactReflectedResolventMeasure, dite_eq_left (Ioo_subset_Icc_self hx)] at he
      exact (((X.reflectedResolventLaw R hcI hAl hlu huC hseg hRate).laplace (Iic y)
        measurableSet_Iic).symm.trans he).trans
          ((G.absorbedResolventLaw R.dual hy.1 hy.2 hI hRate).laplace (Ici x) measurableSet_Ici)
    have h := eq_of_positive_laplace_moments hU hV (hBnd X.path hXm (Iic y))
      (hBnd G.path hYm (Ici x)) hEq (show 0 < (t : ℝ) from ht)
      (hUR.tendsto.mono_left nhdsWithin_le_nhds) (hVR.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [U, V, Real.toNNReal_coe] using h
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    change (Measure.map (X.path 0) P).real (Iic y) =
      (Measure.map (G.path 0) P).real (Ici x)
    have hX₀ : X.path 0 = fun _ => x := funext
      (X.path_initial R hcI hseg (Icc_subset_Icc hAl.le huC.le (Ioo_subset_Icc_self hx)))
    have hG₀ : G.path 0 = fun _ => y := funext G.path_initial
    rw [hX₀, hG₀, Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]
    rw [measureReal_def, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Ici]
    by_cases hxy : x ≤ y
    · rw [indicator_of_mem (show x ∈ Iic y from hxy), indicator_of_mem (show y ∈ Ici x from hxy)]
      rfl
    · rw [indicator_of_notMem (show x ∉ Iic y from hxy),
        indicator_of_notMem (show y ∉ Ici x from hxy)]


include R in
/-- Compact Siegmund duality for the actual source reflected diffusion and
the conservative absorbed dual, at all times and interior threshold starts.
Both artificial compact endpoints lie in the source regularity interval. -/
theorem compact_reflected_absorbed_siegmund
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (G : ScalarCompactHorizonFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) l u y)
    (t : ℝ≥0) :
    (Measure.map ((F ⟨x, Ioo_subset_Icc_self hx⟩).path t) P).real (Iic y) =
      (Measure.map (G.path t) P).real (Ici x) :=
  compact_reflected_absorbed_siegmund_of_noAtom F R hc hAl hlu huC hseg hx hy G
    (fun _ hs => (F ⟨x, Ioo_subset_Icc_self hx⟩).fixedTime_singleton_zero R
      (hseg (Ioo_subset_Icc_self hc)) hAl hlu huC hseg hs y) t

/-- Exact source regularity constructs the actual compact reflected and
conservative absorbed families on the supplied Brownian basis and proves
their interior Siegmund CDF identity for every observation time. -/
theorem exists_compact_reflected_absorbed_siegmund_of_regular
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ Ioo A C)
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) :
    ∃ (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
      (G : ∀ y : Ioo l u, ScalarCompactHorizonFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) l u y.val),
      ∀ (x y : Ioo l u) (t : ℝ≥0),
        (Measure.map ((F ⟨x.val,Ioo_subset_Icc_self x.property⟩).path t) P).real (Iic y.val) =
          (Measure.map ((G y).path t) P).real (Ici x.val) := by
  let F (x : Icc l u) :=
    (exists_compact_reflectedScaleFamily_of_regular hB ℱ hBa hind hnull R
      (hseg (Ioo_subset_Icc_self hc)) hAl hlu huC hseg x.property).some
  let G (y : Ioo l u) :=
    (exists_scalar_compact_horizon_family_of_regular hB ℱ hBa hind hnull R.dual
      A l y.val u C hAl y.property.1 y.property.2 huC hseg).some
  exact ⟨F, G, fun x y t =>
    compact_reflected_absorbed_siegmund F R hc hAl hlu huC hseg x.property y.property (G y) t⟩

end InterlacingDiffusions.Stochastic
