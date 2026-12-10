module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactAbsorbed
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryNeumann

/-! Speed primitives intertwine the actual compact reflected and
conservative absorbed dual resolvent occupations. -/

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

/-- Full discounted occupation of the actual source-coordinate
scale-reflected path. -/
def reflectedDiscountOccupation (rate : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  scalarDiscountOccupation (fun t => F.path t ω) ⊤ rate f

/-- The full actual reflected occupation represents any genuine compact
Neumann Poisson solution. Exact (R) only uses continuous source drift. -/
theorem reflectedDiscountOccupation_eq_poisson
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hx : x ∈ Icc l u)
    {rate : ℝ} (hRate : 0 < rate) (v f : ℝ → ℝ)
    (hv : ContDiffOn ℝ 2 v (Ioo A C)) (hf : ContinuousOn f (Icc l u))
    (hODE : ∀ z ∈ Icc l u, rate * v z - scalarDiffusionGenerator a b v z = f z)
    (hvl : deriv v l = 0) (hvu : deriv v u = 0) :
    Integrable (F.reflectedDiscountOccupation rate f) P ∧
      (∫ ω, F.reflectedDiscountOccupation rate f ω ∂P) = v x := by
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
  let T := scalarInteriorHorizon
  let cap (n : ℕ) (ω : Ω) := Real.exp (-rate * (T n : ℝ)) * ψ (F.reflected.path (T n) ω)
  let occ (n : ℕ) (ω : Ω) := scalarDiscountOccupation (fun t => F.path t ω) (T n) rate f
  have hDynkin (n : ℕ) := F.scale_discounted_dynkin_cap hs hRate ψ hψ D₁ D₂ hD₁ hD₂'
    (hNeumann l hl hvl) (hNeumann u hu hvu) (T n)
  have hG (n : ℕ) : F.scaleDiscountGeneratorIntegral rate ψ (T n) =ᵐ[P] fun ω => -occ n ω := by
    filter_upwards [F.scale_path_regular hs] with ω hw
    change F.scaleDiscountGeneratorIntegral rate ψ (T n) ω =
      -scalarDiscountOccupation (fun t => F.path t ω) (T n) rate f
    rw [scalarDiscountOccupation_finite, ← integral_neg]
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
    rw [integral_congr_ae (hG n), integral_neg, hvψ x hx] at h
    linarith only [h]
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hf
  let D₀ : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hreg := F.path_regular R hc hAl hlu huC hseg
  have hlim := scalarDiscountOccupation_top_integrable_tendsto F.path
    (hreg.mono fun _ h => h.1) (hreg.mono fun _ h => h.2) hRate f hf D₀
    (fun z hz => (hD z hz).trans (le_max_left _ _)) hOccI
  obtain ⟨V, hV⟩ := (isCompact_Icc : IsCompact (Icc (s l) (s u))).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hZero : Tendsto (fun n => ∫ ω, cap n ω ∂P) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (scalarInteriorHorizon_discount_tendsto rate hRate V)
    have hBound : ∀ᵐ ω ∂P, ‖cap n ω‖ ≤ Real.exp (-rate * (T n : ℝ)) * V := by
      filter_upwards [F.scale_path_regular hs] with ω hb
      change ‖Real.exp (-rate * (T n : ℝ)) * ψ (F.reflected.path (T n) ω)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hV _ (hb.2 (T n))) (Real.exp_nonneg _)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hBound
  have hVal : Tendsto (fun n => ∫ ω, occ n ω ∂P) atTop (𝓝 (v x)) := by
    simp_rw [hOcc]
    simpa only [sub_zero] using
      (show Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)) from tendsto_const_nhds).sub hZero
  exact ⟨hlim.1, tendsto_nhds_unique hlim.2 hVal⟩

end ScalarCompactReflectedScaleFamily

/-- Actual start-indexed compact reflected occupation with zero extension
in the starting coordinate outside the closed interval. -/
def compactReflectedOccupationExpectation
    (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
    (rate : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : x ∈ Icc l u then ∫ ω, (F ⟨x,h⟩).reflectedDiscountOccupation rate f ω ∂P else 0

/-- The actual compact reflected resolvent and the conservative absorbed
Siegmund-dual resolvent satisfy the Appendix speed-primitive identity. -/
theorem compact_reflected_absorbed_resolvent_intertwining
    (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {y : ℝ} (hly : l < y) (hyu : y < u)
    (G : ScalarCompactHorizonFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) l u y)
    {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    scalarSpeedIntegral a b c k l (compactReflectedOccupationExpectation F rate f) y =
      ∫ ω, G.absorbedDiscountOccupation rate (scalarSpeedIntegral a b c k l f) ω ∂P := by
  obtain ⟨v, hv, hEq, hL, hU⟩ := R.exists_compact_neumann_poisson hAl hlu huC hseg hRate f hf
  have hcI : c ∈ I := hseg (Ioo_subset_Icc_self hc)
  have hIn : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hJ : Icc l u ⊆ Ioo A C := fun _ hz => ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩
  obtain ⟨hw, hg, hEq', hwL, hwU⟩ :=
    R.compact_neumann_speedPrimitive_absorbed hAl hlu huC hseg hc hk hRate hv hf hEq hL hU
  have hP := G.absorbedDiscountOccupation_eq_poisson R.dual hAl hly hyu huC hseg hRate
    (scalarSpeedIntegral a b c k l v) (scalarSpeedIntegral a b c k l f) hw (hg.mono hJ)
    hEq' (by rw [hwL]; field_simp [hRate.ne']) (by rw [hwU]; field_simp [hRate.ne'])
  rw [hP.2]
  unfold scalarSpeedIntegral
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hly.le] at hz
  have hzu : z ∈ Icc l u := ⟨hz.1, hz.2.trans hyu.le⟩
  change scalarSpeedDensity a b c k z * compactReflectedOccupationExpectation F rate f z = _
  rw [compactReflectedOccupationExpectation, dite_eq_left hzu]
  have he := (F ⟨z,hzu⟩).reflectedDiscountOccupation_eq_poisson R hcI hAl hlu huC hseg hzu
    hRate v f hv (hf.mono hIn) hEq hL hU
  rw [he.2]

end InterlacingDiffusions.Stochastic
