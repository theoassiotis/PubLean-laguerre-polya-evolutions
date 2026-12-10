module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedEstimates
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactThreshold

/-! Exact resolvent threshold duality on the actual conservative mixed
compact paths. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology Interval CompactlySupported
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private def mixedLeftBaseRamp (y : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 1) * max 0 (z - y))

private theorem mixedLeftBaseRamp_continuous (y : ℝ) (n : ℕ) :
    Continuous (mixedLeftBaseRamp y n) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul
    (continuous_const.max (continuous_id.sub continuous_const))))

private theorem mixedLeftBaseRamp_mem_Icc (y : ℝ) (n : ℕ) (z : ℝ) :
    mixedLeftBaseRamp y n z ∈ Icc 0 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ ?_)⟩
  exact mul_nonneg (by positivity) (le_max_left _ _)

private theorem mixedLeftBaseRamp_norm_le (y : ℝ) (n : ℕ) (z : ℝ) :
    ‖mixedLeftBaseRamp y n z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mixedLeftBaseRamp_mem_Icc y n z).1]
  exact (mixedLeftBaseRamp_mem_Icc y n z).2

private theorem mixedLeftBaseRamp_tendsto (y z : ℝ) :
    Tendsto (fun n => mixedLeftBaseRamp y n z) atTop
      (𝓝 ((Iic y).indicator (fun _ => (1 : ℝ)) z)) := by
  by_cases hz : z ∈ Iic y
  · rw [indicator_of_mem hz]
    have he (n : ℕ) : mixedLeftBaseRamp y n z = 1 := by
      simp [mixedLeftBaseRamp, max_eq_left (sub_nonpos.mpr (show z ≤ y from hz))]
    simp_rw [he]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem hz]
    have hzy : 0 < z - y := sub_pos.mpr (lt_of_not_ge hz)
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (z - y))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_atTop.mpr ⟨N, fun n h => h⟩] with n h
    have hn : 1 / (z - y) ≤ (n : ℝ) + 1 :=
      (hN.trans (Nat.cast_le.mpr h)).trans (le_add_of_nonneg_right zero_le_one)
    have hp := (div_le_iff₀ hzy).mp hn
    dsimp only [mixedLeftBaseRamp]
    rw [max_eq_right hzy.le, max_eq_left (sub_nonpos.mpr hp)]

private def closedLeftRamp (y u : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  mixedLeftBaseRamp y n z - mixedLeftBaseRamp y n u

private theorem closedLeftRamp_zero (y u : ℝ) (n : ℕ) : closedLeftRamp y u n u = 0 :=
  sub_self _

private theorem closedLeftRamp_continuous (y u : ℝ) (n : ℕ) : Continuous (closedLeftRamp y u n) :=
  (mixedLeftBaseRamp_continuous y n).sub continuous_const

private theorem closedLeftRamp_norm_le (y u : ℝ) (n : ℕ) (z : ℝ) :
    ‖closedLeftRamp y u n z‖ ≤ 1 := by
  have hz := mixedLeftBaseRamp_mem_Icc y n z
  have hu := mixedLeftBaseRamp_mem_Icc y n u
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · dsimp only [closedLeftRamp]
    linarith only [hz.1,hu.2]
  · dsimp only [closedLeftRamp]
    linarith only [hz.2,hu.1]

private theorem closedLeftRamp_tendsto {y u : ℝ} (hyu : y < u) (z : ℝ) :
    Tendsto (fun n => closedLeftRamp y u n z) atTop (𝓝 ((Iic y).indicator (fun _ => (1 : ℝ)) z)) := by
  have h := (mixedLeftBaseRamp_tendsto y z).sub (mixedLeftBaseRamp_tendsto y u)
  rw [indicator_of_notMem (show u ∉ Iic y from not_le_of_gt hyu), sub_zero] at h
  exact h

private theorem integral_closedLeftRamp_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] {y u : ℝ} (hyu : y < u) :
    Tendsto (fun n => ∫ z, closedLeftRamp y u n z ∂μ) atTop (𝓝 (μ.real (Iic y))) := by
  rw [← integral_indicator_one measurableSet_Iic]
  exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (closedLeftRamp_continuous y u n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun z => closedLeftRamp_norm_le y u n z)
    (Eventually.of_forall fun z => closedLeftRamp_tendsto hyu z)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c : ℝ}
  (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
  (R : ScalarDiffusionRegularOn a b I)

private theorem mixedOccupation_closedLeftRamp_tendsto
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) (x : ℝ) {y : ℝ} (hyu : y < u) :
    Tendsto (fun n => compactMixedOccupationExpectation F true rate (closedLeftRamp y u n) x) atTop
      (𝓝 ((compactMixedResolventMeasure F R hc hAl hlu huC hseg hRate x).real (Iic y))) := by
  let μ := compactMixedResolventMeasure F R hc hAl hlu huC hseg hRate x
  let : IsFiniteMeasure μ := compactMixedResolventMeasure_isFinite F R hc hAl hlu huC hseg hRate x
  exact (integral_closedLeftRamp_tendsto μ hyu).congr (fun n =>
    compactMixedResolventMeasure_integral_eq_occupation F R hc hAl hlu huC hseg hRate
      (closedLeftRamp y u n) (closedLeftRamp_continuous y u n) x)

/-- Every lower-tail resolvent probability is Lipschitz in the actual
reflected starting point, including starts at the compact endpoints and interior thresholds. -/
theorem compactMixedResolventMeasure_Iic_lipschitz
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {rate : ℝ} (hRate : 0 < rate) :
    ∃ D : ℝ≥0, ∀ y : ℝ, y < u → LipschitzOnWith D
      (fun x => (compactMixedResolventMeasure F R (hseg (Ioo_subset_Icc_self hc))
        hAl hlu huC hseg hRate x).real (Iic y)) (Icc l u) := by
  obtain ⟨D, hD⟩ := compactMixedOccupationExpectation_uniform_lipschitz F R hc hAl hlu huC hseg hRate
  refine ⟨D, fun y hyu => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  have hcI : c ∈ I := hseg (Ioo_subset_Icc_self hc)
  have hxL := mixedOccupation_closedLeftRamp_tendsto F R hcI hAl hlu huC hseg hRate x hyu
  have hzL := mixedOccupation_closedLeftRamp_tendsto F R hcI hAl hlu huC hseg hRate z hyu
  apply le_of_tendsto (hxL.dist hzL)
  exact Eventually.of_forall fun n =>
    lipschitzOnWith_iff_dist_le_mul.mp
      (hD _ (closedLeftRamp_continuous y u n) (closedLeftRamp_zero y u n) (fun z _ => closedLeftRamp_norm_le y u n z))
      x hx z hz


/-- The actual mixed compact resolvent CDFs agree after
testing the starting-point variable against any continuous source test. -/
theorem compact_mixed_resolvent_threshold_tests
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {y : ℝ} (hly : l < y) (hyu : y < u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) I A l y u C c)
    {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : Continuous f) (hfu : f u = 0) :
    let hcI := hseg (Ioo_subset_Icc_self hc)
    (∫ x in l..u, scalarSpeedDensity a b c k x * f x *
      (compactMixedResolventMeasure F R hcI hAl hlu huC hseg hRate x).real (Iic y)) =
      ∫ x in l..u, scalarSpeedDensity a b c k x * f x *
        (G.mixedResolventLaw R.dual hcI hAl hlu huC hseg false hRate).law.real (Ici x) := by
  let hcI := hseg (Ioo_subset_Icc_self hc)
  let hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  let η := volume.restrict (Ioc l u)
  let m := scalarSpeedDensity a b c k
  let U := compactMixedOccupationExpectation F true rate f
  let ν := compactMixedResolventMeasure F R hcI hAl hlu huC hseg hRate
  let D := G.mixedResolventLaw R.dual hcI hAl hlu huC hseg false hRate
  let : IsFiniteMeasure D.law := D.finite
  let M := (scalarResolventTimeMeasure rate).real univ
  have hm : ContinuousOn m (Icc l u) := (R.speedDensity_continuousOn hcI hk).mono hI
  have hU : ContinuousOn U (Icc l u) :=
    compactMixedOccupationExpectation_continuousOn F R hcI hAl hlu huC hseg hRate f hf.continuousOn hfu
  have hMF : Integrable (fun z => m z * f z) η :=
    (hm.mul hf.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hMU : Integrable (fun z => m z * U z) η :=
    (hm.mul hU).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hR (n : ℕ) : ContinuousOn (compactMixedOccupationExpectation F true rate (closedLeftRamp y u n)) (Icc l u) :=
    compactMixedOccupationExpectation_continuousOn F R hcI hAl hlu huC hseg hRate
      (closedLeftRamp y u n) (closedLeftRamp_continuous y u n).continuousOn
      (closedLeftRamp_zero y u n)
  have hRbound (n : ℕ) (z : ℝ) (hz : z ∈ Icc l u) :
      ‖compactMixedOccupationExpectation F true rate (closedLeftRamp y u n) z‖ ≤ M := by
    let : IsFiniteMeasure (ν z) := compactMixedResolventMeasure_isFinite F R hcI hAl hlu huC hseg hRate z
    rw [← compactMixedResolventMeasure_integral_eq_occupation F R hcI hAl hlu huC hseg hRate
      (closedLeftRamp y u n) (closedLeftRamp_continuous y u n)]
    have hb := norm_integral_le_of_norm_le_const (μ := ν z)
      (Eventually.of_forall (closedLeftRamp_norm_le y u n))
    rw [one_mul, measureReal_def, compactMixedResolventMeasure_mass F R hcI hAl hlu huC hseg hRate hz] at hb
    exact hb
  have hFirst : Tendsto (fun n => ∫ z, m z * f z *
        compactMixedOccupationExpectation F true rate (closedLeftRamp y u n) z ∂η) atTop
      (𝓝 (∫ z, m z * f z * (ν z).real (Iic y) ∂η)) := by
    have hMeas (n : ℕ) : AEStronglyMeasurable (fun z => m z * f z *
        compactMixedOccupationExpectation F true rate (closedLeftRamp y u n) z) η :=
      (((hm.mul hf.continuousOn).mul (hR n)).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    apply tendsto_integral_of_dominated_convergence (fun z => ‖m z * f z‖ * M)
      hMeas (hMF.norm.mul_const M)
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l u) measurableSet_Ioc] with z hz
      change ‖m z * f z * compactMixedOccupationExpectation F true rate (closedLeftRamp y u n) z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hRbound n z (Ioc_subset_Icc_self hz)) (norm_nonneg _)
    · exact Eventually.of_forall fun z =>
        (mixedOccupation_closedLeftRamp_tendsto F R hcI hAl hlu huC hseg hRate z hyu).const_mul (m z * f z)
  have hSecond : Tendsto (fun n => ∫ z, m z * U z * closedLeftRamp y u n z ∂η) atTop
      (𝓝 (∫ z, m z * U z * (Iic y).indicator (fun _ => (1 : ℝ)) z ∂η)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖m z * U z‖)
      (fun n => hMU.aestronglyMeasurable.mul (closedLeftRamp_continuous y u n).aestronglyMeasurable)
      hMU.norm
    · intro n
      exact Eventually.of_forall fun z => by
        change ‖m z * U z * closedLeftRamp y u n z‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (closedLeftRamp_norm_le y u n z)
    · exact Eventually.of_forall fun z => (closedLeftRamp_tendsto hyu z).const_mul (m z * U z)
  have hApproach (n : ℕ) :
      (∫ z, m z * f z * compactMixedOccupationExpectation F true rate (closedLeftRamp y u n) z ∂η) =
        ∫ z, m z * U z * closedLeftRamp y u n z ∂η := by
    have hs := compactMixedOccupationExpectation_speed_symmetry F R hc hAl hlu huC hseg hk hRate
      f (closedLeftRamp y u n) hf.continuousOn (closedLeftRamp_continuous y u n).continuousOn
      hfu (closedLeftRamp_zero y u n)
    rw [intervalIntegral.integral_of_le hlu.le, intervalIntegral.integral_of_le hlu.le] at hs
    calc
      _ = ∫ z, m z * closedLeftRamp y u n z * U z ∂η := hs
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => mul_right_comm _ _ _)
  have hEq := tendsto_nhds_unique (hFirst.congr hApproach) hSecond
  have hRestrict :
      (∫ z, m z * U z * (Iic y).indicator (fun _ => (1 : ℝ)) z ∂η) =
        ∫ z in l..y, m z * U z := by
    have he : (fun z => m z * U z * (Iic y).indicator (fun _ => (1 : ℝ)) z) =
        (Iic y).indicator (fun z => m z * U z) := by
      funext z
      by_cases hz : z ∈ Iic y
      · simp only [indicator_of_mem hz, mul_one]
      · simp only [indicator_of_notMem hz, mul_zero]
    have hSet : Ioc l u ∩ Iic y = Ioc l y := by
      ext z
      exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.trans hyu.le⟩, hz.2⟩⟩
    rw [he, show η = volume.restrict (Ioc l u) from rfl, setIntegral_indicator measurableSet_Iic,
      hSet, intervalIntegral.integral_of_le hly.le]
  have hInter := compact_mixed_resolvent_intertwining F R hc hAl hlu huC hseg
    ⟨hly.le,hyu.le⟩ G hk hRate f hf.continuousOn hfu
  have hCl : ContinuousOn (scalarSpeedIntegral a b c k l f) (Icc l u) := by
    intro z hz
    exact (R.hasDerivAt_speedIntegral hf.continuousOn hcI hk
      (hI ⟨le_rfl, hlu.le⟩) (hI hz)).continuousAt.continuousWithinAt
  have hD := D.test_continuousOn_compact hlu.le ((G.mixedPath_regular R.dual hcI hAl hlu huC hseg false).mono fun _ h => h.2)
    (scalarSpeedIntegral a b c k l f) hCl
  change (∫ z, scalarSpeedIntegral a b c k l f z ∂D.law) =
    ∫ ω, G.mixedDiscountOccupation false rate (scalarSpeedIntegral a b c k l f) ω ∂P at hD
  change (∫ z in l..u, m z * f z * (ν z).real (Iic y)) =
    ∫ z in l..u, m z * f z * D.law.real (Ici z)
  calc
    _ = ∫ z, m z * f z * (ν z).real (Iic y) ∂η := intervalIntegral.integral_of_le hlu.le
    _ = _ := hEq
    _ = _ := hRestrict
    _ = _ := hInter
    _ = _ := hD.symm
    _ = _ := integral_intervalPrimitive_eq_upperTail D.law hlu.le D.support
      (fun z => m z * f z) (hm.mul hf.continuousOn)


/-- Pointwise Siegmund duality of the genuine positive-discount compact
resolvent CDFs at interior starting positions. -/
theorem compact_mixed_resolvent_cdf
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {y : ℝ} (hly : l < y) (hyu : y < u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) I A l y u C c)
    {rate : ℝ} (hRate : 0 < rate) {x : ℝ} (hx : x ∈ Ioo l u) :
    let hcI := hseg (Ioo_subset_Icc_self hc)
    (compactMixedResolventMeasure F R hcI hAl hlu huC hseg hRate x).real (Iic y) =
      (G.mixedResolventLaw R.dual hcI hAl hlu huC hseg false hRate).law.real (Ici x) := by
  let hcI := hseg (Ioo_subset_Icc_self hc)
  let hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  let J := Ioo l u
  let μ := volume.restrict J
  let m (z : ℝ) := scalarSpeedDensity a b c 1 z * (u - z)
  let ν := compactMixedResolventMeasure F R hcI hAl hlu huC hseg hRate
  let D := G.mixedResolventLaw R.dual hcI hAl hlu huC hseg false hRate
  let : IsFiniteMeasure D.law := D.finite
  let U (z : ℝ) := (ν z).real (Iic y)
  let V (z : ℝ) := D.law.real (Ici z)
  let M := (scalarResolventTimeMeasure rate).real univ
  have h₁ : (0 : ℝ) < 1 := by norm_num
  obtain ⟨L, hL⟩ := compactMixedResolventMeasure_Iic_lipschitz F R hc hAl hlu huC hseg hRate
  have hU : ContinuousOn U J := (hL y hyu).continuousOn.mono Ioo_subset_Icc_self
  have hV : ContinuousOn V J := fun z hz =>
    (measureReal_Ici_continuousAt_of_singleton_zero D.law
      (G.mixedResolventLaw_singleton_interior R.dual hcI hAl hlu huC hseg false hRate hz)).continuousWithinAt
  have hUB (z : ℝ) (hz : z ∈ J) : U z ≤ M := by
    let : IsFiniteMeasure (ν z) := compactMixedResolventMeasure_isFinite F R hcI hAl hlu huC hseg hRate z
    calc
      U z ≤ (ν z).real univ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = M := congrArg ENNReal.toReal
        (compactMixedResolventMeasure_mass F R hcI hAl hlu huC hseg hRate (Ioo_subset_Icc_self hz))
  have hVB (z : ℝ) : V z ≤ M := by
    calc
      V z ≤ D.law.real univ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = M := congrArg ENNReal.toReal D.mass
  have hm : ContinuousOn m (Icc l u) := ((R.speedDensity_continuousOn hcI h₁).mono hI).mul
    (continuous_const.sub continuous_id).continuousOn
  obtain ⟨Dₘ, hDₘ⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hm
  have hi (W : ℝ → ℝ) (hW : ContinuousOn W J) (hn : ∀ z ∈ J, 0 ≤ W z)
      (hb : ∀ z ∈ J, W z ≤ M) : Integrable (fun z => m z * W z) μ := by
    have hMeas : AEStronglyMeasurable (fun z => m z * W z) μ :=
      ((hm.mono Ioo_subset_Icc_self).mul hW).aestronglyMeasurable measurableSet_Ioo
    refine (MemLp.of_bound hMeas (Dₘ * M) ?_ : MemLp (fun z => m z * W z) 1 μ).integrable le_rfl
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with z hz
    rw [norm_mul, Real.norm_eq_abs (W z), abs_of_nonneg (hn z hz)]
    exact mul_le_mul (hDₘ z (Ioo_subset_Icc_self hz)) (hb z hz) (hn z hz)
      ((norm_nonneg _).trans (hDₘ z (Ioo_subset_Icc_self hz)))
  have hiU := hi U hU (fun _ _ => ENNReal.toReal_nonneg) hUB
  have hiV := hi V hV (fun _ _ => ENNReal.toReal_nonneg) (fun z _ => hVB z)
  let μU := μ.withDensity (fun z => ENNReal.ofReal (m z * U z))
  let : IsFiniteMeasure μU := isFiniteMeasure_withDensity_ofReal hiU.hasFiniteIntegral
  have hMeas (f : C_c(ℝ, ℝ)) :
      (∫ z, f z ∂μU) = ∫ z, (m z * U z) * f z ∂μ := by
    change (∫ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (m z * U z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (show AEMeasurable (fun z => ENNReal.ofReal (m z * U z)) μ from hiU.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with z hz
    change (ENNReal.ofReal (m z * U z)).toReal • f z = (m z * U z) * f z
    have hn : 0 ≤ m z * U z :=
      mul_nonneg (mul_pos (R.speedDensity_pos h₁ (hI (Ioo_subset_Icc_self hz))) (sub_pos.mpr hz.2)).le ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
  have hTest (f : C_c(ℝ, ℝ)) :
      (∫ z, f z ∂μU) = ∫ z, (m z * V z) * f z ∂μ := by
    rw [hMeas f]
    let g (z : ℝ) := (u - z) * f z
    have hg : Continuous g := (continuous_const.sub continuous_id).mul f.continuous
    have hgu : g u = 0 := by simp [g]
    have h := compact_mixed_resolvent_threshold_tests F R hc hAl hlu huC hseg
      hly hyu G h₁ hRate g hg hgu
    change (∫ z in l..u, scalarSpeedDensity a b c 1 z * g z * U z) =
      ∫ z in l..u, scalarSpeedDensity a b c 1 z * g z * V z at h
    rw [intervalIntegral.integral_of_le hlu.le, intervalIntegral.integral_of_le hlu.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
    calc
      _ = ∫ z, scalarSpeedDensity a b c 1 z * g z * U z ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by dsimp only [m,g]; ring
      _ = ∫ z, scalarSpeedDensity a b c 1 z * g z * V z ∂μ := h
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by dsimp only [m,g]; ring
  obtain ⟨_, he⟩ := measure_identification_of_signed_compact_tests μU μ (fun z => m z * V z) hiV hTest
  have he' := (withDensity_eq_iff_of_sigmaFinite
    (show AEMeasurable (fun z => ENNReal.ofReal (m z * U z)) μ from hiU.aemeasurable.ennreal_ofReal)
    (show AEMeasurable (fun z => ENNReal.ofReal (m z * V z)) μ from hiV.aemeasurable.ennreal_ofReal)).mp he
  have hAE : U =ᵐ[μ] V := by
    filter_upwards [he', ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with z hz hJz
    have hpos : 0 < m z := mul_pos (R.speedDensity_pos h₁ (hI (Ioo_subset_Icc_self hJz)))
      (sub_pos.mpr hJz.2)
    have hez := congrArg ENNReal.toReal hz
    have hU₀ : 0 ≤ m z * U z := mul_nonneg hpos.le ENNReal.toReal_nonneg
    have hV₀ : 0 ≤ m z * V z := mul_nonneg hpos.le ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal hU₀, ENNReal.toReal_ofReal hV₀] at hez
    exact mul_left_cancel₀ hpos.ne' hez
  exact Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo hU hV hx

end InterlacingDiffusions.Stochastic
