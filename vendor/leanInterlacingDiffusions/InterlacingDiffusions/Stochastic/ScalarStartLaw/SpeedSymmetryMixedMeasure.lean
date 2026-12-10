module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedCrossDuality
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactConservativeMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedScaleAtomlessness

/-! Genuine conservative mixed resolvent laws and their interior atomlessness. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

/-- A measurable continuous version agrees with the actual absorbed mixed
path on one event for every observation time. -/
theorem exists_mixedPath_measurable_version (hWalls : s l < s u) (reflectLower : Bool) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (X t)) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω = F.mixedPath reflectLower t ω) := by
  obtain ⟨Z,hZc,hZm,hZ⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification
    F.reflected.path (fun t => (F.reflected.adapted t).mono (ℱ.le t))
    ((F.scale_path_regular hWalls).mono fun _ h => h.1)
  let q := halfLineSensor (!reflectLower) (if reflectLower then s u else s l) Z
  let τ := boundedClosedExitTime q
  let X (t : ℝ≥0) (ω : Ω) := F.model.inverse (Z (τ t ω) ω)
  let ℱ₀ : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hZa : StronglyAdapted ℱ₀ Z := fun t => (hZm.measurable.comp measurable_prodMk_left).stronglyMeasurable
  have hτ (t : ℝ≥0) : Measurable (τ t) := by
    have hm : Measurable (fun ω => (τ t ω : WithTop ℝ≥0)) :=
      boundedClosedExitTime_measurable_of_continuous ℱ₀ q (halfLineSensor_stronglyAdapted hZa _ _)
        (fun ω => halfLineSensor_continuous _ _ _ ω (hZc ω)) t
    have h := WithTop.measurable_untopA.comp hm
    change Measurable (fun ω => WithTop.untopA (τ t ω : WithTop ℝ≥0)) at h
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using h
  refine ⟨X, fun t => (F.model.smooth.continuous.measurable.comp
    (hZm.measurable.comp ((hτ t).prodMk measurable_id))).stronglyMeasurable, ?_⟩
  filter_upwards [hZ] with ω hω t
  have he : τ t ω = F.mixedClock reflectLower t ω := by
    unfold τ q mixedClock compactScalarOneWallExit halfLineExitClock boundedClosedExitTime
    simp only [halfLineSensor, hω]
  change F.model.inverse (Z (τ t ω) ω) = F.model.inverse (F.reflected.path (F.mixedClock reflectLower t ω) ω)
  rw [he,hω]

/-- The full discounted law of the actual mixed path retains its absorbing
atom, while its pathwise and fixed-time formulas use the original path. -/
def mixedResolventLaw (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (reflectLower : Bool) {rate : ℝ} (hRate : 0 < rate) :
    FullScalarDiscountedLaw P (F.mixedPath reflectLower) (Icc l u) rate := Classical.choice (by
  have hI := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hs : s l < s u := R.scalePrimitive_strictMonoOn hc (by norm_num)
    (hI ⟨le_rfl,hlu.le⟩) (hI ⟨hlu.le,le_rfl⟩) hlu
  obtain ⟨X,hXm,hX⟩ := F.exists_mixedPath_measurable_version hs reflectLower
  have hreg := F.mixedPath_regular R hc hAl hlu huC hseg reflectLower
  have hC : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [hX,hreg] with ω hx hω
    rw [show (X · ω) = (F.mixedPath reflectLower · ω) from funext hx]
    exact hω.1
  have hBnd : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc l u := by
    filter_upwards [hX,hreg] with ω hx hω t
    rw [hx]
    exact hω.2 t
  obtain ⟨L⟩ := exists_fullScalarDiscountedLaw_of_continuous X hXm hC measurableSet_Icc hBnd hRate
  refine ⟨⟨L.law,L.finite,L.support,L.mass,?_,?_⟩⟩
  · intro f hf hBf
    rw [L.test f hf hBf]
    apply integral_congr_ae
    filter_upwards [hX] with ω hx
    rw [show (X · ω) = (F.mixedPath reflectLower · ω) from funext hx]
  · intro S hS
    rw [L.laplace S hS]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only
    rw [Measure.map_congr (hX.mono fun _ h => h t.toNNReal)])

/-- A positive-time mixed law can have its absorbing endpoint atom. Its
interior singletons have zero mass. -/
theorem mixedPath_fixedTime_singleton_zero (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (reflectLower : Bool) {t : ℝ≥0} (ht : 0 < t) {z : ℝ} (hz : z ∈ Ioo l u) :
    (P.map (F.mixedPath reflectLower t)) {z} = 0 := by
  have hIn : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hIn.trans hseg
  have hl : l ∈ Icc l u := ⟨le_rfl,hlu.le⟩
  have hu : u ∈ Icc l u := ⟨hlu.le,le_rfl⟩
  have hs : s l < s u := R.scalePrimitive_strictMonoOn hc (by norm_num) (hI hl) (hI hu) hlu
  obtain ⟨X,hXm,hX⟩ := F.exists_mixedPath_measurable_version hs reflectLower
  rw [← Measure.map_congr (hX.mono fun _ h => h t), Measure.map_apply (hXm t).measurable
    (measurableSet_singleton _)]
  have hAtom := F.fixedTime_singleton_zero R hc hAl hlu huC hseg ht z
  rw [Measure.map_apply ((F.path_adapted t).mono (ℱ.le t)).measurable (measurableSet_singleton _)] at hAtom
  apply measure_mono_null_ae _ hAtom
  filter_upwards [hX,F.mixedClock_hits hs reflectLower t] with ω hx hHit hω
  have hEq : F.mixedPath reflectLower t ω = z := (hx t).symm.trans hω
  by_cases hlt : F.mixedClock reflectLower t ω < t
  · change F.model.inverse (F.reflected.path (F.mixedClock reflectLower t ω) ω) = z at hEq
    rw [hHit hlt] at hEq
    cases reflectLower
    · simp only [Bool.false_eq_true, ite_false] at hEq
      rw [F.model.inverse_scale_on_compact R hc hseg (hIn hl)] at hEq
      exact False.elim (hz.1.ne hEq)
    · simp only [ite_true] at hEq
      rw [F.model.inverse_scale_on_compact R hc hseg (hIn hu)] at hEq
      exact False.elim (hz.2.ne hEq.symm)
  · have htime := le_antisymm (F.mixedClock_le reflectLower t ω) (not_lt.mp hlt)
    change F.path t ω = z
    simpa only [mixedPath,htime] using hEq

theorem mixedResolventLaw_singleton_interior (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (reflectLower : Bool) {rate : ℝ} (hRate : 0 < rate) {z : ℝ} (hz : z ∈ Ioo l u) :
    (F.mixedResolventLaw R hc hAl hlu huC hseg reflectLower hRate).law {z} = 0 := by
  let L := F.mixedResolventLaw R hc hAl hlu huC hseg reflectLower hRate
  let : IsFiniteMeasure L.law := L.finite
  have h := L.laplace {z} (measurableSet_singleton z)
  have he : (∫ t in Ioi (0 : ℝ), Real.exp (-rate * t) *
        (P.map (F.mixedPath reflectLower t.toNNReal)).real {z}) = 0 := by
    refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioi (0 : ℝ))) ℝ ℝ)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only
    rw [measureReal_def, F.mixedPath_fixedTime_singleton_zero R hc hAl hlu huC hseg reflectLower
      (Real.toNNReal_pos.mpr ht) hz, ENNReal.toReal_zero, mul_zero]
  exact ((ENNReal.toReal_eq_zero_iff _).mp (h.trans he)).resolve_right (measure_ne_top _ _)

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
