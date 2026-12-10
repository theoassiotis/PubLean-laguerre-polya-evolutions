module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedMeasure
public import InterlacingDiffusions.Analysis.ScalarPoissonEnergy

/-! Symmetry and a spatial Lipschitz bound for actual mixed compact
resolvents with tests vanishing at the absorbing wall. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c : ℝ}
  (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
  (R : ScalarDiffusionRegularOn a b I)

include R in
/-- Bilinear symmetry of actual mixed compact occupation for tests vanishing
at the absorbing endpoint. -/
theorem compactMixedOccupationExpectation_speed_symmetry
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate)
    (f g : ℝ → ℝ) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hfu : f u = 0) (hgu : g u = 0) :
    (∫ x in l..u, scalarSpeedDensity a b c k x * f x * compactMixedOccupationExpectation F true rate g x) =
      ∫ x in l..u, scalarSpeedDensity a b c k x * g x * compactMixedOccupationExpectation F true rate f x := by
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b (Ioo A C) := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun z hz => R.positive z (hJI hz)
    drift := R.drift.mono hJI }
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  obtain ⟨v, hv, hvEq, hvL, hvU⟩ := R.exists_compact_mixed_poisson hAl hlu huC hseg hRate f hf
  obtain ⟨w, hw, hwEq, hwL, hwU⟩ := R.exists_compact_mixed_poisson hAl hlu huC hseg hRate g hg
  have hvU₀ : v u = 0 := by rw [hvU, hfu, zero_div]
  have hwU₀ : w u = 0 := by rw [hwU, hgu, zero_div]
  have he (p r : ℝ → ℝ) (hp : ContinuousOn p I) (hr : ContDiffOn ℝ 2 r (Ioo A C))
      (hrEq : ∀ z ∈ Icc l u, rate * r z - scalarDiffusionGenerator a b r z = p z)
      (hrL : deriv r l = 0) (hrU : r u = 0) (hpU : p u = 0) (z : ℝ) (hz : z ∈ Icc l u) :
      compactMixedOccupationExpectation F true rate p z = r z := by
    rw [compactMixedOccupationExpectation, dite_eq_left hz]
    exact ((F ⟨z,hz⟩).mixedDiscountOccupation_eq_poisson_of_zero R (hJI hc) hAl hlu huC hseg
      hz true hRate r p hr (hp.mono hI) hrEq hrL hrU hpU).2
  calc
    _ = ∫ x in l..u, scalarSpeedDensity a b c k x * w x * f x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hlu.le] at hx
      change scalarSpeedDensity a b c k x * f x * compactMixedOccupationExpectation F true rate g x = _
      rw [he g w hg hw hwEq hwL hwU₀ hgu x hx]
      ring
    _ = ∫ x in l..u, scalarSpeedDensity a b c k x * v x * g x :=
      RJ.integral_speed_poisson_symmetry hv hw hc hk ⟨hAl,hlu.trans huC⟩
        ⟨hAl.trans hlu,huC⟩ hlu.le
        (fun z hz => by linarith only [hvEq z hz]) (fun z hz => by linarith only [hwEq z hz])
        (by simp [scalarScaleFlux, hvL, hwL]) (by simp [hvU₀, hwU₀])
        (hf.mono hI) (hg.mono hI)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hlu.le] at hx
      change _ = scalarSpeedDensity a b c k x * g x * compactMixedOccupationExpectation F true rate f x
      rw [he f v hf hv hvEq hvL hvU₀ hfu x hx]
      ring

include R in
/-- Continuous source forcing gives a continuous actual compact resolvent
as a function of the initial position on the closed carrier. -/
theorem compactMixedOccupationExpectation_continuousOn
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {rate : ℝ} (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) (hfu : f u = 0) :
    ContinuousOn (compactMixedOccupationExpectation F true rate f) (Icc l u) := by
  obtain ⟨v, hv, hEq, hL, hU⟩ := R.exists_compact_mixed_poisson hAl hlu huC hseg hRate f hf
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hU₀ : v u = 0 := by rw [hU, hfu, zero_div]
  apply (hv.continuousOn.mono (show Icc l u ⊆ Ioo A C from
    fun _ hz => ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩)).congr
  intro z hz
  rw [compactMixedOccupationExpectation, dite_eq_left hz]
  exact ((F ⟨z,hz⟩).mixedDiscountOccupation_eq_poisson_of_zero R hc hAl hlu huC hseg hz true hRate
    v f hv (hf.mono hI) hEq hL hU₀ hfu).2

/-- The actual mixed compact resolvent measure extended by zero at
starts outside its closed carrier. -/
def compactMixedResolventMeasure
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) (z : ℝ) : Measure ℝ :=
  if h : z ∈ Icc l u then ((F ⟨z,h⟩).mixedResolventLaw R hc hAl hlu huC hseg true hRate).law else 0

theorem compactMixedResolventMeasure_isFinite
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) (z : ℝ) :
    IsFiniteMeasure (compactMixedResolventMeasure F R hc hAl hlu huC hseg hRate z) := by
  by_cases hz : z ∈ Icc l u
  · rw [compactMixedResolventMeasure, dite_eq_left hz]
    exact ((F ⟨z,hz⟩).mixedResolventLaw R hc hAl hlu huC hseg true hRate).finite
  · rw [compactMixedResolventMeasure, dite_eq_right hz]
    infer_instance

theorem compactMixedResolventMeasure_integral_eq_occupation
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) (f : ℝ → ℝ) (hf : Continuous f) (z : ℝ) :
    (∫ y, f y ∂compactMixedResolventMeasure F R hc hAl hlu huC hseg hRate z) =
      compactMixedOccupationExpectation F true rate f z := by
  by_cases hz : z ∈ Icc l u
  · rw [compactMixedResolventMeasure, compactMixedOccupationExpectation, dite_eq_left hz, dite_eq_left hz]
    apply ((F ⟨z,hz⟩).mixedResolventLaw R hc hAl hlu huC hseg true hRate).test f hf.measurable
    exact (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hf.continuousOn
  · rw [compactMixedResolventMeasure, compactMixedOccupationExpectation,
      dite_eq_right hz, dite_eq_right hz, integral_zero_measure]

theorem compactMixedResolventMeasure_mass
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) {z : ℝ} (hz : z ∈ Icc l u) :
    compactMixedResolventMeasure F R hc hAl hlu huC hseg hRate z univ =
      scalarResolventTimeMeasure rate univ := by
  rw [compactMixedResolventMeasure, dite_eq_left hz]
  exact ((F ⟨z,hz⟩).mixedResolventLaw R hc hAl hlu huC hseg true hRate).mass

include R in
/-- Bounded continuous forcings give a common Lipschitz bound for their
actual mixed resolvent means on the closed compact interval. -/
theorem compactMixedOccupationExpectation_uniform_lipschitz
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {rate : ℝ} (hRate : 0 < rate) :
    ∃ D : ℝ≥0, ∀ f : ℝ → ℝ, Continuous f → f u = 0 → (∀ z ∈ Icc l u, ‖f z‖ ≤ 1) →
      LipschitzOnWith D (compactMixedOccupationExpectation F true rate f) (Icc l u) := by
  let J := Ioo A C
  have hJI : J ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b J := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun z hz => R.positive z (hJI hz)
    drift := R.drift.mono hJI }
  have hJ : Icc l u ⊆ J := fun _ hz => ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩
  have hI := hJ.trans hJI
  have hlJ : l ∈ J := hJ ⟨le_rfl, hlu.le⟩
  have hcI : c ∈ I := hJI hc
  have h₁ : (0 : ℝ) < 1 := by norm_num
  let p := scalarScaleDensity a b c 1
  let m := scalarSpeedDensity a b c 1
  let ρ := scalarResolventTimeMeasure rate
  let M := ρ.real univ
  have hp : ContinuousOn p (Icc l u) := (R.scaleDensity_continuousOn hcI 1).mono hI
  have hm : ContinuousOn m (Icc l u) := (R.speedDensity_continuousOn hcI h₁).mono hI
  obtain ⟨DP, hDP⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hp
  obtain ⟨DM, hDM⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hm
  let D := max DP 0 * (max DM 0 * (rate * M + 1) * (u - l))
  have hD₀ : 0 ≤ D := by
    dsimp [D]
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    positivity
  refine ⟨⟨D,hD₀⟩, ?_⟩
  intro f hf hfu hfB
  obtain ⟨v, hv, hEq, hL, hU⟩ :=
    R.exists_compact_mixed_poisson hAl hlu huC hseg hRate f hf.continuousOn
  have hU₀ : v u = 0 := by rw [hU, hfu, zero_div]
  have hV (z : ℝ) (hz : z ∈ Icc l u) : compactMixedOccupationExpectation F true rate f z = v z := by
    rw [compactMixedOccupationExpectation, dite_eq_left hz]
    exact ((F ⟨z,hz⟩).mixedDiscountOccupation_eq_poisson_of_zero R hcI hAl hlu huC hseg hz true hRate
      v f hv hf.continuousOn hEq hL hU₀ hfu).2
  have hVB (z : ℝ) (hz : z ∈ Icc l u) : ‖v z‖ ≤ M := by
    let L := (F ⟨z,hz⟩).mixedResolventLaw R hcI hAl hlu huC hseg true hRate
    let : IsFiniteMeasure L.law := L.finite
    have he := L.test f hf.measurable ⟨1, hfB⟩
    have h' : (∫ y, f y ∂L.law) = compactMixedOccupationExpectation F true rate f z := by
      rwa [compactMixedOccupationExpectation, dite_eq_left hz]
    have hSup : ∀ᵐ y ∂L.law, ‖f y‖ ≤ 1 :=
      (ae_iff.mpr L.support : ∀ᵐ y ∂L.law, y ∈ Icc l u).mono fun y hy => hfB y hy
    have hb := norm_integral_le_of_norm_le_const hSup
    rw [one_mul, measureReal_def, L.mass] at hb
    rw [← hV z hz, ← h']
    exact hb
  have hDiff (z : ℝ) (hz : z ∈ Icc l u) : DifferentiableAt ℝ v z :=
    (hv.differentiableOn (by norm_num) z (hJ hz)).differentiableAt (isOpen_Ioo.mem_nhds (hJ hz))
  have hDv (z : ℝ) (hz : z ∈ Icc l u) : ‖deriv v z‖ ≤ D := by
    have hseg' : uIcc l z ⊆ Icc l u := by
      rw [uIcc_of_le hz.1]
      exact Icc_subset_Icc_right hz.2
    have hO (t : ℝ) (ht : t ∈ uIcc l z) :
        scalarDiffusionGenerator a b v t - rate * v t = -f t := by
      linarith only [hEq t (hseg' ht)]
    have hF := RJ.scaleFlux_sub_eq_speedIntegral hv hf.continuousOn hc h₁ hlJ (hJ hz) hO
    have hZ : scalarScaleFlux a b c 1 v l = 0 := by simp [scalarScaleFlux, hL]
    rw [hZ, sub_zero] at hF
    have hMv : IntervalIntegrable (fun t => m t * v t) volume l z :=
      ((hm.mul (hv.continuousOn.mono hJ)).mono hseg').intervalIntegrable
    have hMf : IntervalIntegrable (fun t => m t * f t) volume l z :=
      ((hm.mul hf.continuousOn).mono hseg').intervalIntegrable
    have hInt : (∫ t in l..z, m t * (rate * v t - f t)) =
        rate * scalarSpeedIntegral a b c 1 l v z - scalarSpeedIntegral a b c 1 l f z := by
      change _ = rate * (∫ t in l..z, m t * v t) - (∫ t in l..z, m t * f t)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hMv.const_mul _) hMf]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      ring
    rw [← hInt, scalarScaleFlux] at hF
    have hval : deriv v z = (∫ t in l..z, m t * (rate * v t - f t)) * p z :=
      (div_eq_iff (scalarScaleDensity_pos a b c h₁ z).ne').mp hF
    have hNorm (t : ℝ) (ht : t ∈ uIoc l z) :
        ‖m t * (rate * v t - f t)‖ ≤ max DM 0 * (rate * M + 1) := by
      have ht' := hseg' (uIoc_subset_uIcc ht)
      rw [norm_mul]
      apply mul_le_mul ((hDM t ht').trans (le_max_left _ _)) _ (norm_nonneg _) (le_max_right _ _)
      calc
        _ ≤ ‖rate * v t‖ + ‖f t‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_mul, Real.norm_eq_abs rate, abs_of_pos hRate]
          exact add_le_add (mul_le_mul_of_nonneg_left (hVB t ht') hRate.le) (hfB t ht')
    have hIbd := intervalIntegral.norm_integral_le_of_norm_le_const hNorm
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1)] at hIbd
    have hR : 0 ≤ max DM 0 * (rate * M + 1) :=
      mul_nonneg (le_max_right _ _) (add_nonneg (mul_nonneg hRate.le ENNReal.toReal_nonneg) zero_le_one)
    rw [hval, norm_mul, mul_comm]
    exact mul_le_mul ((hDP z hz).trans (le_max_left _ _))
      (hIbd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 l) hR))
      (norm_nonneg _) (le_max_right _ _)
  have hLip : LipschitzOnWith ⟨D,hD₀⟩ v (Icc l u) :=
    (convex_Icc l u).lipschitzOnWith_of_nnnorm_deriv_le hDiff
      (fun z hz => NNReal.coe_le_coe.mp (hDv z hz))
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro z hz y hy
  rw [hV z hz, hV y hy]
  exact lipschitzOnWith_iff_dist_le_mul.mp hLip z hz y hy

end InterlacingDiffusions.Stochastic
