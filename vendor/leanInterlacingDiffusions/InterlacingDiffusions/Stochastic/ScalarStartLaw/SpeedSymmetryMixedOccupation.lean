module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedStoppedDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactAbsorbed
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedPoisson

/-! The actual compact diffusion reflected at one wall and absorbed at the
opposite wall, together with its discounted Poisson representation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}

namespace ScalarCompactReflectedScaleFamily

variable (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

/-- The literal first hit of the absorbing wall capped at the observation time. -/
def mixedClock (reflectLower : Bool) (T : ℝ≥0) : Ω → ℝ≥0 :=
  compactScalarOneWallExit reflectLower (s l) (s u) F.reflected.path T

/-- Actual source-coordinate path frozen at its first absorbing-wall hit. -/
def mixedPath (reflectLower : Bool) (t : ℝ≥0) (ω : Ω) : ℝ :=
  F.path (F.mixedClock reflectLower t ω) ω

theorem mixedClock_le (reflectLower : Bool) (T : ℝ≥0) (ω : Ω) :
    F.mixedClock reflectLower T ω ≤ T := halfLineExitClock_le _ _ _ _ _

theorem mixedClock_prefix (reflectLower : Bool) {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    F.mixedClock reflectLower t ω = min t (F.mixedClock reflectLower T ω) :=
  boundedClosedExitTime_prefix _ _ _ ht ω

theorem mixedPath_regular (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (reflectLower : Bool) :
    ∀ᵐ ω ∂P, Continuous (F.mixedPath reflectLower · ω) ∧
      ∀ t, F.mixedPath reflectLower t ω ∈ Icc l u := by
  filter_upwards [F.path_regular R hc hAl hlu huC hseg] with ω h
  refine ⟨h.1.comp ?_, fun t => h.2 _⟩
  let τ := compactScalarOneWallLifetime reflectLower (s l) (s u) F.reflected.path ω
  have he (t : ℝ≥0) : ((F.mixedClock reflectLower t ω : ℝ≥0) : WithTop ℝ≥0) = min (↑t) τ :=
    compactScalarOneWallExit_eq_min_lifetime _ _ _ _ _ _
  by_cases htop : τ = ⊤
  · have hEq : (fun t => F.mixedClock reflectLower t ω) = id := by
      funext t
      apply WithTop.coe_injective
      rw [he t, htop, min_eq_left le_top]
      rfl
    rw [hEq]
    exact continuous_id
  · obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp htop
    have hEq : (fun t => F.mixedClock reflectLower t ω) = fun t => min t q := by
      funext t
      exact WithTop.coe_injective (by rw [he t, ← hq, WithTop.coe_min])
    rw [hEq]
    exact continuous_id.min continuous_const

/-- The absorbing endpoint has actually been reached if the hit precedes the cap. -/
theorem mixedClock_hits (hWalls : s l < s u) (reflectLower : Bool) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, F.mixedClock reflectLower T ω < T →
      F.reflected.path (F.mixedClock reflectLower T ω) ω = if reflectLower then s u else s l := by
  filter_upwards [F.scale_path_regular hWalls] with ω h hit
  let q := halfLineSensor (!reflectLower) (if reflectLower then s u else s l) F.reflected.path
  have hClosed := boundedClosedExitTime_touch q T ω (halfLineSensor_continuous _ _ _ ω h.1) hit
  have hBounds := h.2 (F.mixedClock reflectLower T ω)
  change q (F.mixedClock reflectLower T ω) ω ≤ 0 at hClosed
  cases reflectLower
  · simp only [q, Bool.not_false, Bool.false_eq_true, ite_false, halfLineSensor, ite_true] at hClosed ⊢
    linarith only [hClosed, hBounds.1]
  · simp only [q, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, halfLineSensor] at hClosed ⊢
    linarith only [hClosed, hBounds.2]

/-- Full discounted occupation of the actual conservatively absorbed mixed path. -/
def mixedDiscountOccupation (reflectLower : Bool) (rate : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  scalarDiscountOccupation (fun t => F.mixedPath reflectLower t ω) ⊤ rate f

/-- The actual mixed resolvent represents the Poisson solution for tests
vanishing at the absorbing endpoint. -/
theorem mixedDiscountOccupation_eq_poisson_of_zero
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hx : x ∈ Icc l u)
    (reflectLower : Bool) {rate : ℝ} (hRate : 0 < rate) (v f : ℝ → ℝ)
    (hv : ContDiffOn ℝ 2 v (Ioo A C)) (hf : ContinuousOn f (Icc l u))
    (hODE : ∀ z ∈ Icc l u, rate * v z - scalarDiffusionGenerator a b v z = f z)
    (hReflect : deriv v (if reflectLower then l else u) = 0)
    (hAbs : v (if reflectLower then u else l) = 0)
    (hAbsTest : f (if reflectLower then u else l) = 0) :
    Integrable (F.mixedDiscountOccupation reflectLower rate f) P ∧
      (∫ ω, F.mixedDiscountOccupation reflectLower rate f ω ∂P) = v x := by
  have h₁ : (0 : ℝ) < 1 := by norm_num
  have hIn : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hIn.trans hseg
  have hJ : Icc l u ⊆ Ioo A C := fun _ hz => ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩
  have hm := R.scalePrimitive_strictMonoOn hc h₁
  have hl : l ∈ Icc l u := ⟨le_rfl, hlu.le⟩
  have hu : u ∈ Icc l u := ⟨hlu.le, le_rfl⟩
  have hs : s l < s u := hm (hI hl) (hI hu) hlu
  have hImage := R.scalePrimitive_image_segment hc h₁ hlu.le hI
  obtain ⟨v₀, hv₀, _, _, hve⟩ := exists_scalar_C2_segment_extension isOpen_Ioo hv hlu.le hJ
  let χ : ℝ → ℝ := fun y => v₀ (F.model.inverse y)
  have hχ : ContDiff ℝ 2 χ := hv₀.comp F.model.smooth
  obtain ⟨ψ, hψ, _, ⟨D₁, D₂, hD₁, hD₂⟩, hψe⟩ := exists_scalar_C2_segment_extension
    isOpen_univ hχ.contDiffOn hs.le (subset_univ _)
  have hD₂' : ∀ y, ‖deriv (deriv ψ) y‖ ≤ (D₂ : ℝ) := by
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hD₂
  have hS (z : ℝ) (hz : z ∈ Icc l u) : s z ∈ Icc (s l) (s u) := by
    rw [← hImage]
    exact ⟨z, hz, rfl⟩
  have hInv (z : ℝ) (hz : z ∈ Icc l u) : F.model.inverse (s z) = z :=
    F.model.inverse_scale_on_compact R hc hseg (hIn hz)
  have hvψ (z : ℝ) (hz : z ∈ Icc l u) : ψ (s z) = v z := by
    rw [(hψe _ (hS z hz)).self_of_nhds]
    change v₀ (F.model.inverse (s z)) = v z
    rw [hInv z hz, (hve z hz).self_of_nhds]
  have hNeumann (z : ℝ) (hz : z ∈ Icc l u) (hz₀ : deriv v z = 0) :
      deriv ψ (s z) = 0 := by
    rw [(hψe _ (hS z hz)).deriv_eq]
    exact F.model.scale_pullback_deriv_zero R hc hseg v₀ hv₀ (hIn hz)
      ((hve z hz).deriv_eq.trans hz₀)
  have hTest (y : ℝ) (hy : y ∈ Icc (s l) (s u)) :
      ψ y = v (F.model.inverse y) ∧
      (1 / 2 : ℝ) * deriv (deriv ψ) y * F.model.noise y^2 - rate * ψ y =
        -f (F.model.inverse y) := by
    rw [← hImage] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hInv z hz]
    refine ⟨hvψ z hz, ?_⟩
    rw [(hψe _ (hS z hz)).deriv.deriv_eq, hvψ z hz]
    change (1 / 2 : ℝ) * deriv (deriv (fun y => v₀ (F.model.inverse y))) (s z) *
      F.model.noise (s z)^2 - rate * v z = -f z
    rw [F.model.scale_pullback_generator R hc hseg v₀ hv₀ (hIn hz)]
    unfold scalarDiffusionGenerator
    rw [(hve z hz).deriv_eq, (hve z hz).deriv.deriv_eq]
    have he := hODE z hz
    unfold scalarDiffusionGenerator at he
    linarith only [he]
  let e := if reflectLower then u else l
  have he : e ∈ Icc l u := by cases reflectLower <;> assumption
  have hReflect' : deriv ψ (if reflectLower then s l else s u) = 0 := by
    cases reflectLower
    · exact hNeumann u hu hReflect
    · exact hNeumann l hl hReflect
  have hsE : s e = if reflectLower then s u else s l := by cases reflectLower <;> rfl
  let T := scalarInteriorHorizon
  let τ (n : ℕ) := F.mixedClock reflectLower (T n)
  let cap (n : ℕ) (ω : Ω) := Real.exp (-rate * (τ n ω : ℝ)) * ψ (F.reflected.path (τ n ω) ω)
  let occ (n : ℕ) (ω : Ω) := scalarDiscountOccupation (fun t => F.mixedPath reflectLower t ω) (T n) rate f
  have hDynkin (n : ℕ) := F.scale_discounted_dynkin_mixed_cap hs hRate reflectLower
    ψ hψ D₁ D₂ hD₁ hD₂' hReflect' (T n)
  have hCut (n : ℕ) : occ n =ᵐ[P] fun ω =>
      scalarDiscountOccupation (fun t => F.path t ω) (τ n ω) rate f := by
    filter_upwards [F.mixedClock_hits hs reflectLower (T n)] with ω hHit
    change scalarDiscountOccupation (fun t => F.mixedPath reflectLower t ω) (T n) rate f =
      scalarDiscountOccupation (fun t => F.path t ω) (τ n ω) rate f
    rw [scalarDiscountOccupation_finite, scalarDiscountOccupation_finite]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      by_cases hr : r ∈ Ioc (0 : ℝ) (T n : ℝ)
      · rw [indicator_of_mem hr]
        have hrT : r.toNNReal ≤ T n := Real.toNNReal_le_iff_le_coe.mpr hr.2
        rw [mixedPath, F.mixedClock_prefix reflectLower hrT ω]
        by_cases h : r ∈ Ioc (0 : ℝ) (τ n ω : ℝ)
        · rw [indicator_of_mem h, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr h.2)]
        · rw [indicator_of_notMem h]
          have hrτ : (τ n ω : ℝ) < r := lt_of_not_ge (fun hrle => h ⟨hr.1,hrle⟩)
          have hτr : τ n ω ≤ r.toNNReal := by exact_mod_cast hrτ.le.trans (Real.le_coe_toNNReal r)
          have hτT : τ n ω < T n := by exact_mod_cast hrτ.trans_le hr.2
          rw [min_eq_right hτr, path, hHit hτT, ← hsE, hInv e he, hAbsTest, mul_zero]
      · rw [indicator_of_notMem hr, indicator_of_notMem (fun h =>
          hr ⟨h.1, h.2.trans (by exact_mod_cast F.mixedClock_le reflectLower (T n) ω)⟩)]
  have hG (n : ℕ) : (fun ω => F.scaleDiscountGeneratorIntegral rate ψ (τ n ω) ω) =ᵐ[P]
      fun ω => -occ n ω := by
    filter_upwards [F.scale_path_regular hs, hCut n] with ω hw hCutω
    rw [hCutω, scalarDiscountOccupation_finite, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    change Real.exp (-rate * r) *
        ((1 / 2 : ℝ) * deriv (deriv ψ) (F.reflected.path r.toNNReal ω) *
          F.model.noise (F.reflected.path r.toNNReal ω)^2 -
          rate * ψ (F.reflected.path r.toNNReal ω)) =
      -(Real.exp (-rate * r) * f (F.path r.toNNReal ω))
    rw [(hTest _ (hw.2 r.toNNReal)).2, path, mul_neg]
  have hOccI (n : ℕ) : Integrable (occ n) P :=
    (((hDynkin n).2.1.congr (hG n)).neg).congr (Eventually.of_forall fun ω => neg_neg (occ n ω))
  have hOcc (n : ℕ) : (∫ ω, occ n ω ∂P) = v x - ∫ ω, cap n ω ∂P := by
    have h := (hDynkin n).2.2
    change (∫ ω, cap n ω ∂P) - ψ (s x) =
      ∫ ω, F.scaleDiscountGeneratorIntegral rate ψ (τ n ω) ω ∂P at h
    rw [integral_congr_ae (hG n), integral_neg, hvψ x hx] at h
    linarith only [h]
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hf
  let D₀ : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hreg := F.mixedPath_regular R hc hAl hlu huC hseg reflectLower
  have hlim := scalarDiscountOccupation_top_integrable_tendsto (F.mixedPath reflectLower)
    (hreg.mono fun _ h => h.1) (hreg.mono fun _ h => h.2) hRate f hf D₀
    (fun z hz => (hD z hz).trans (le_max_left _ _)) hOccI
  obtain ⟨V, hV⟩ := (isCompact_Icc : IsCompact (Icc (s l) (s u))).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hZero : Tendsto (fun n => ∫ ω, cap n ω ∂P) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (scalarInteriorHorizon_discount_tendsto rate hRate (max V 0))
    have hBound : ∀ᵐ ω ∂P, ‖cap n ω‖ ≤ Real.exp (-rate * (T n : ℝ)) * max V 0 := by
      filter_upwards [F.scale_path_regular hs, F.mixedClock_hits hs reflectLower (T n)] with ω hb hHit
      by_cases ht : τ n ω < T n
      · have hZero : ψ (F.reflected.path (τ n ω) ω) = 0 := by
          rw [hHit ht, ← hsE, hvψ e he, hAbs]
        simp only [cap, hZero, mul_zero, norm_zero]
        positivity
      · have heq : τ n ω = T n := le_antisymm (F.mixedClock_le reflectLower (T n) ω) (not_lt.mp ht)
        simp only [cap, heq, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left ((hV _ (hb.2 (T n))).trans (le_max_left _ _)) (Real.exp_nonneg _)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hBound
  have hVal : Tendsto (fun n => ∫ ω, occ n ω ∂P) atTop (𝓝 (v x)) := by
    simp_rw [hOcc]
    simpa only [sub_zero] using
      (show Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)) from tendsto_const_nhds).sub hZero
  exact ⟨hlim.1, tendsto_nhds_unique hlim.2 hVal⟩

end ScalarCompactReflectedScaleFamily

end InterlacingDiffusions.Stochastic
