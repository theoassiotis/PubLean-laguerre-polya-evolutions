module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedOccupation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedLifetime

/-! Actual original-coordinate one-wall SDER up to the absorbing endpoint
of the same conservative mixed compact path. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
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

/-- On a common full-probability event the physical path and scale path
are related by the actual increasing scale throughout the compact lifetime. -/
theorem scale_source_path_agreement (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) :
    ∀ᵐ ω ∂P, ∀ t, F.reflected.path t ω = s (F.path t ω) := by
  have hk : (0 : ℝ) < 1 := by norm_num
  have hIn : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hIn.trans hseg
  have hs := R.scalePrimitive_strictMonoOn hc hk (hI ⟨le_rfl,hlu.le⟩) (hI ⟨hlu.le,le_rfl⟩) hlu
  filter_upwards [F.scale_path_regular hs] with ω hω t
  obtain ⟨z,hz,he⟩ : F.reflected.path t ω ∈ s '' Icc l u := by
    rw [R.scalePrimitive_image_segment hc hk hlu.le hI]
    exact hω.2 t
  rw [← he]
  change s z = s (F.model.inverse (F.reflected.path t ω))
  rw [← he, F.model.inverse_scale_on_compact R hc hseg (hIn hz)]

/-- The mixed absorbing clock is the first hit of the opposite original
coordinate wall, with the same deterministic time cap. -/
theorem mixedClock_eq_source_exit (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (reflectLower : Bool) :
    ∀ᵐ ω ∂P, ∀ T,
      F.mixedClock reflectLower T ω = compactScalarOneWallExit reflectLower l u F.path T ω := by
  have hI := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hl : l ∈ I := hI ⟨le_rfl,hlu.le⟩
  have hu : u ∈ I := hI ⟨hlu.le,le_rfl⟩
  have hm := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
  filter_upwards [F.scale_source_path_agreement R hc hAl hlu huC hseg,
    F.path_regular R hc hAl hlu huC hseg] with ω hScale hRange T
  have hSense (t : ℝ≥0) :
      halfLineSensor (!reflectLower) (if reflectLower then s u else s l) F.reflected.path t ω ≤ 0 ↔
        halfLineSensor (!reflectLower) (if reflectLower then u else l) F.path t ω ≤ 0 := by
    have ht : F.path t ω ∈ I := hI (hRange.2 t)
    cases reflectLower
    · simp only [Bool.not_false, Bool.false_eq_true, ite_false, halfLineSensor, ite_true,
        sub_nonpos, hScale]
      exact hm.le_iff_le ht hl
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, halfLineSensor,
        sub_nonpos, hScale]
      exact hm.le_iff_le hu ht
  unfold mixedClock compactScalarOneWallExit halfLineExitClock boundedClosedExitTime
  simp only [hSense]

private theorem stieltjes_zero_on_no_contact_prefix
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (h0 : k 0 = 0)
    {Z : ℝ≥0 → ℝ} {e : ℝ} {τ T : ℝ≥0} (hτ : τ ≤ T)
    (hContact : ∀ᵐ t ∂k.measure.restrict (Iic T), Z t = e)
    (hAvoid : ∀ t < τ, Z t ≠ e) : ∀ t ≤ τ, k t = 0 := by
  intro t ht
  by_cases hτ₀ : τ = 0
  · have hZero : t = 0 := le_antisymm (hτ₀ ▸ ht) bot_le
    rw [hZero, h0]
  have hStrict (r : ℝ≥0) (hr : r < τ) : k r = 0 := by
    have hNull := ae_iff.mp hContact
    have hIocZero : k.measure.restrict (Iic T) (Ioc 0 r) = 0 :=
      measure_mono_null (fun v hv => hAvoid v (hv.2.trans_lt hr)) hNull
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc 0 r ⊆ Iic T from fun _ hz => hz.2.trans (hr.le.trans hτ))]
      at hIocZero
    exact (Reflection.stieltjes_eq_of_measure_Ioc_zero k bot_le hIocZero).symm.trans h0
  have hC : IsClosed {v | k v = 0} := isClosed_eq hk continuous_const
  have htC : t ∈ closure (Ico 0 τ) := by
    rw [closure_Ico (Ne.symm hτ₀)]
    exact ⟨bot_le, ht⟩
  exact hC.closure_subset_iff.mpr (fun v hv => hStrict v hv.2) htC

/-- Through the true absorbing-wall clock the mixed path agrees with an
actual source-coordinate one-wall SDER of volatility `sqrt (2 * a)` and
drift `b`. The other continuous regulator is zero through the hit itself. -/
theorem exists_mixed_source_oneWallPrefixEquation (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (reflectLower : Bool) (T : ℝ≥0) :
    ∃ Q : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      reflectLower (compactScalarOneWall reflectLower l u) (F.mixedClock reflectLower T),
      Q.path = F.path ∧
      ∀ ω t, t ≤ F.mixedClock reflectLower T ω → Q.path t ω = F.mixedPath reflectLower t ω := by
  obtain ⟨S,hPath,_,hLa,hUa,_⟩ :=
    F.exists_source_reflectedPrefixEquation_with_regulator_agreement R hc hAl hlu huC hseg hnull T
  let τ := F.mixedClock reflectLower T
  let K (ω : Ω) := if reflectLower then S.lowerPush ω else S.upperPush ω
  have hτ (ω : Ω) : τ ω ≤ T := F.mixedClock_le reflectLower T ω
  have hContact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(K ω).measure.restrict (Iic (τ ω)),
      S.path t ω = compactScalarOneWall reflectLower l u ω t := by
    cases reflectLower
    · exact S.upper_contact.mono fun ω hω =>
        ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hτ ω)) hω
    · exact S.lower_contact.mono fun ω hω =>
        ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hτ ω)) hω
  have hOther : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      (if reflectLower then S.upperPush ω t else S.lowerPush ω t) = 0 := by
    filter_upwards [S.lower_contact, S.upper_contact, S.continuous_lower, S.continuous_upper,
      S.lower_zero, S.upper_zero, F.scale_source_path_agreement R hc hAl hlu huC hseg]
      with ω hL hU hLc hUc hL₀ hU₀ hScale
    have hAvoid (v : ℝ≥0) (hv : v < τ ω) : S.path v ω ≠ (if reflectLower then u else l) := by
      intro heq
      let q := halfLineSensor (!reflectLower) (if reflectLower then s u else s l) F.reflected.path
      have hvPos : 0 < q v ω := boundedClosedExitTime_before q T ω v hv
      rw [hPath] at heq
      have hsc := hScale v
      rw [heq] at hsc
      cases reflectLower <;> simp [q,halfLineSensor,hsc] at hvPos
    cases reflectLower
    · exact stieltjes_zero_on_no_contact_prefix (S.lowerPush ω) hLc hL₀ (hτ ω) hL hAvoid
    · exact stieltjes_zero_on_no_contact_prefix (S.upperPush ω) hUc hU₀ (hτ ω) hU hAvoid
  refine ⟨{
    path := S.path
    noise := S.noise
    drift := S.drift
    push := K
    adapted := S.adapted
    continuous_path := S.continuous_path
    continuous_push := by cases reflectLower; exact S.continuous_upper; exact S.continuous_lower
    push_zero := by cases reflectLower; exact S.upper_zero; exact S.lower_zero
    push_adapted := by cases reflectLower; exact hUa; exact hLa
    wall_bound := by
      cases reflectLower
      · exact S.upper_bound.mono fun ω h t ht => h t (ht.trans (hτ ω))
      · exact S.lower_bound.mono fun ω h t ht => h t (ht.trans (hτ ω))
    contact := hContact
    noise_adapted := S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := S.drift_adapted
    drift_continuous := S.drift_continuous
    drift_integrable := S.drift_integrable
    noise_prefix := S.noise_prefix.mono fun ω h t ht => h t (ht.trans (hτ ω))
    drift_prefix := S.drift_prefix.mono fun ω h t ht => h t (ht.trans (hτ ω))
    integral_equation := ?_ }, hPath, ?_⟩
  · filter_upwards [S.integral_equation,hOther] with ω hS hO t ht
    have hEq := hS t (ht.trans (hτ ω))
    have hZero := hO t ht
    cases reflectLower
    · change S.lowerPush ω t = 0 at hZero
      simpa only [Bool.false_eq_true, ite_false, K, hZero, zero_sub] using hEq
    · change S.upperPush ω t = 0 at hZero
      simpa only [ite_true, K, hZero, sub_zero] using hEq
  · intro ω t ht
    change S.path t ω = F.path (F.mixedClock reflectLower t ω) ω
    rw [hPath, F.mixedClock_prefix reflectLower (ht.trans (hτ ω)) ω, min_eq_left ht]

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
