module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactAbsorbedCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactReflectedEstimates
public import InterlacingDiffusions.Kernel.SignedCompactTestIdentification
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! The checked compact Appendix operator identity determines the actual
resolvent CDFs. Continuous threshold approximants use a uniformly bounded
Neumann flux in the start variable. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology Interval CompactlySupported
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private def closedLeftRamp (y : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 1) * max 0 (z - y))

private theorem closedLeftRamp_continuous (y : ℝ) (n : ℕ) :
    Continuous (closedLeftRamp y n) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul
    (continuous_const.max (continuous_id.sub continuous_const))))

private theorem closedLeftRamp_mem_Icc (y : ℝ) (n : ℕ) (z : ℝ) :
    closedLeftRamp y n z ∈ Icc 0 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ ?_)⟩
  exact mul_nonneg (by positivity) (le_max_left _ _)

private theorem closedLeftRamp_norm_le (y : ℝ) (n : ℕ) (z : ℝ) :
    ‖closedLeftRamp y n z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (closedLeftRamp_mem_Icc y n z).1]
  exact (closedLeftRamp_mem_Icc y n z).2

private theorem closedLeftRamp_tendsto (y z : ℝ) :
    Tendsto (fun n => closedLeftRamp y n z) atTop
      (𝓝 ((Iic y).indicator (fun _ => (1 : ℝ)) z)) := by
  by_cases hz : z ∈ Iic y
  · rw [indicator_of_mem hz]
    have he (n : ℕ) : closedLeftRamp y n z = 1 := by
      simp [closedLeftRamp, max_eq_left (sub_nonpos.mpr (show z ≤ y from hz))]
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
    dsimp only [closedLeftRamp]
    rw [max_eq_right hzy.le, max_eq_left (sub_nonpos.mpr hp)]

private theorem integral_closedLeftRamp_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Tendsto (fun n => ∫ z, closedLeftRamp y n z ∂μ) atTop (𝓝 (μ.real (Iic y))) := by
  rw [← integral_indicator_one measurableSet_Iic]
  exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (closedLeftRamp_continuous y n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun z => closedLeftRamp_norm_le y n z)
    (Eventually.of_forall fun z => closedLeftRamp_tendsto y z)

/-- A finite measure of an accumulated source test is the integral of that
test against the actual upper-tail probabilities. The supported terminal
law retains possible mass at both endpoints. -/
theorem integral_intervalPrimitive_eq_upperTail (μ : Measure ℝ) [IsFiniteMeasure μ]
    {l u : ℝ} (hlu : l ≤ u) (hμ : μ (Icc l u)ᶜ = 0)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc l u)) :
    (∫ y, (∫ x in l..y, w x) ∂μ) = ∫ x in l..u, w x * μ.real (Ici x) := by
  let η := volume.restrict (Ioc l u)
  let D : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  let V (x y : ℝ) : ℝ := D.indicator (fun q => w q.1) (x,y)
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  have hi : Integrable w η := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hVI : Integrable (uncurry V) (η.prod μ) := by
    have h := hi.comp_fst μ
    change Integrable (D.indicator (fun q => w q.1)) (η.prod μ)
    exact h.indicator hD
  calc
    _ = ∫ y, ∫ x, V x y ∂η ∂μ := by
      apply integral_congr_ae
      have hs : ∀ᵐ y ∂μ, y ∈ Icc l u := ae_iff.mpr hμ
      filter_upwards [hs] with y hy
      have he : (fun x => V x y) = (Iic y).indicator w := by
        funext x
        by_cases h : x ≤ y
        · exact (indicator_of_mem (show (x,y) ∈ D from h) _).trans
            (indicator_of_mem (show x ∈ Iic y from h) _).symm
        · exact (indicator_of_notMem (show (x,y) ∉ D from h) _).trans
            (indicator_of_notMem (show x ∉ Iic y from h) _).symm
      have hSet : Ioc l u ∩ Iic y = Ioc l y := by
        ext z
        exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.trans hy.2⟩, hz.2⟩⟩
      rw [he, show η = volume.restrict (Ioc l u) from rfl, setIntegral_indicator measurableSet_Iic,
        hSet, intervalIntegral.integral_of_le hy.1]
    _ = ∫ x, ∫ y, V x y ∂μ ∂η := (integral_integral_swap hVI).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hlu]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        have he : (fun y => V x y) = (Ici x).indicator (fun _ => w x) := by
          funext y
          by_cases h : x ≤ y
          · exact (indicator_of_mem (show (x,y) ∈ D from h) _).trans
              (indicator_of_mem (show y ∈ Ici x from h) (fun _ => w x)).symm
          · exact (indicator_of_notMem (show (x,y) ∉ D from h) _).trans
              (indicator_of_notMem (show y ∉ Ici x from h) (fun _ => w x)).symm
        simp only [he, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c : ℝ}
  (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
  (R : ScalarDiffusionRegularOn a b I)

private theorem reflectedOccupation_closedLeftRamp_tendsto
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    {rate : ℝ} (hRate : 0 < rate) (x y : ℝ) :
    Tendsto (fun n => compactReflectedOccupationExpectation F rate (closedLeftRamp y n) x) atTop
      (𝓝 ((compactReflectedResolventMeasure F R hc hAl hlu huC hseg hRate x).real (Iic y))) := by
  let μ := compactReflectedResolventMeasure F R hc hAl hlu huC hseg hRate x
  let : IsFiniteMeasure μ := compactReflectedResolventMeasure_isFinite F R hc hAl hlu huC hseg hRate x
  exact (integral_closedLeftRamp_tendsto μ y).congr (fun n =>
    compactReflectedResolventMeasure_integral_eq_occupation F R hc hAl hlu huC hseg hRate
      (closedLeftRamp y n) (closedLeftRamp_continuous y n) x)

/-- Every lower-tail resolvent probability is Lipschitz in the actual
reflected starting point, including starts at the compact endpoints. -/
theorem compactReflectedResolventMeasure_Iic_lipschitz
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {rate : ℝ} (hRate : 0 < rate) :
    ∃ D : ℝ≥0, ∀ y : ℝ, LipschitzOnWith D
      (fun x => (compactReflectedResolventMeasure F R (hseg (Ioo_subset_Icc_self hc))
        hAl hlu huC hseg hRate x).real (Iic y)) (Icc l u) := by
  obtain ⟨D, hD⟩ := compactReflectedOccupationExpectation_uniform_lipschitz F R hc hAl hlu huC hseg hRate
  refine ⟨D, fun y => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  have hcI : c ∈ I := hseg (Ioo_subset_Icc_self hc)
  have hxL := reflectedOccupation_closedLeftRamp_tendsto F R hcI hAl hlu huC hseg hRate x y
  have hzL := reflectedOccupation_closedLeftRamp_tendsto F R hcI hAl hlu huC hseg hRate z y
  apply le_of_tendsto (hxL.dist hzL)
  exact Eventually.of_forall fun n =>
    lipschitzOnWith_iff_dist_le_mul.mp
      (hD _ (closedLeftRamp_continuous y n) (fun z _ => closedLeftRamp_norm_le y n z))
      x hx z hz


/-- The actual compact reflected and absorbed resolvent CDFs agree after
testing the starting-point variable against any continuous source test. -/
theorem compact_reflected_absorbed_resolvent_threshold_tests
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {y : ℝ} (hly : l < y) (hyu : y < u)
    (G : ScalarCompactHorizonFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) l u y)
    {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : Continuous f) :
    let hcI := hseg (Ioo_subset_Icc_self hc)
    let hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
    (∫ x in l..u, scalarSpeedDensity a b c k x * f x *
      (compactReflectedResolventMeasure F R hcI hAl hlu huC hseg hRate x).real (Iic y)) =
      ∫ x in l..u, scalarSpeedDensity a b c k x * f x *
        (G.absorbedResolventLaw R.dual hly hyu hI hRate).law.real (Ici x) := by
  let hcI := hseg (Ioo_subset_Icc_self hc)
  let hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  let η := volume.restrict (Ioc l u)
  let m := scalarSpeedDensity a b c k
  let U := compactReflectedOccupationExpectation F rate f
  let ν := compactReflectedResolventMeasure F R hcI hAl hlu huC hseg hRate
  let D := G.absorbedResolventLaw R.dual hly hyu hI hRate
  let : IsFiniteMeasure D.law := D.finite
  let M := (scalarResolventTimeMeasure rate).real univ
  have hm : ContinuousOn m (Icc l u) := (R.speedDensity_continuousOn hcI hk).mono hI
  have hU : ContinuousOn U (Icc l u) :=
    compactReflectedOccupationExpectation_continuousOn F R hcI hAl hlu huC hseg hRate f hf.continuousOn
  have hMF : Integrable (fun z => m z * f z) η :=
    (hm.mul hf.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hMU : Integrable (fun z => m z * U z) η :=
    (hm.mul hU).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hR (n : ℕ) : ContinuousOn (compactReflectedOccupationExpectation F rate (closedLeftRamp y n)) (Icc l u) :=
    compactReflectedOccupationExpectation_continuousOn F R hcI hAl hlu huC hseg hRate
      (closedLeftRamp y n) (closedLeftRamp_continuous y n).continuousOn
  have hRbound (n : ℕ) (z : ℝ) (hz : z ∈ Icc l u) :
      ‖compactReflectedOccupationExpectation F rate (closedLeftRamp y n) z‖ ≤ M := by
    let : IsFiniteMeasure (ν z) := compactReflectedResolventMeasure_isFinite F R hcI hAl hlu huC hseg hRate z
    rw [← compactReflectedResolventMeasure_integral_eq_occupation F R hcI hAl hlu huC hseg hRate
      (closedLeftRamp y n) (closedLeftRamp_continuous y n)]
    have hb := norm_integral_le_of_norm_le_const (μ := ν z)
      (Eventually.of_forall (closedLeftRamp_norm_le y n))
    rw [one_mul, measureReal_def, compactReflectedResolventMeasure_mass F R hcI hAl hlu huC hseg hRate hz] at hb
    exact hb
  have hFirst : Tendsto (fun n => ∫ z, m z * f z *
        compactReflectedOccupationExpectation F rate (closedLeftRamp y n) z ∂η) atTop
      (𝓝 (∫ z, m z * f z * (ν z).real (Iic y) ∂η)) := by
    have hMeas (n : ℕ) : AEStronglyMeasurable (fun z => m z * f z *
        compactReflectedOccupationExpectation F rate (closedLeftRamp y n) z) η :=
      (((hm.mul hf.continuousOn).mul (hR n)).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    apply tendsto_integral_of_dominated_convergence (fun z => ‖m z * f z‖ * M)
      hMeas (hMF.norm.mul_const M)
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc l u) measurableSet_Ioc] with z hz
      change ‖m z * f z * compactReflectedOccupationExpectation F rate (closedLeftRamp y n) z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hRbound n z (Ioc_subset_Icc_self hz)) (norm_nonneg _)
    · exact Eventually.of_forall fun z =>
        (reflectedOccupation_closedLeftRamp_tendsto F R hcI hAl hlu huC hseg hRate z y).const_mul (m z * f z)
  have hSecond : Tendsto (fun n => ∫ z, m z * U z * closedLeftRamp y n z ∂η) atTop
      (𝓝 (∫ z, m z * U z * (Iic y).indicator (fun _ => (1 : ℝ)) z ∂η)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖m z * U z‖)
      (fun n => hMU.aestronglyMeasurable.mul (closedLeftRamp_continuous y n).aestronglyMeasurable)
      hMU.norm
    · intro n
      exact Eventually.of_forall fun z => by
        change ‖m z * U z * closedLeftRamp y n z‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (closedLeftRamp_norm_le y n z)
    · exact Eventually.of_forall fun z => (closedLeftRamp_tendsto y z).const_mul (m z * U z)
  have hApproach (n : ℕ) :
      (∫ z, m z * f z * compactReflectedOccupationExpectation F rate (closedLeftRamp y n) z ∂η) =
        ∫ z, m z * U z * closedLeftRamp y n z ∂η := by
    have hs := compactReflectedOccupationExpectation_speed_symmetry F R hc hAl hlu huC hseg hk hRate
      f (closedLeftRamp y n) hf.continuousOn (closedLeftRamp_continuous y n).continuousOn
    rw [intervalIntegral.integral_of_le hlu.le, intervalIntegral.integral_of_le hlu.le] at hs
    calc
      _ = ∫ z, m z * closedLeftRamp y n z * U z ∂η := hs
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
  have hInter := compact_reflected_absorbed_resolvent_intertwining F R hc hAl hlu huC hseg
    hly hyu G hk hRate f hf.continuousOn
  have hCl : ContinuousOn (scalarSpeedIntegral a b c k l f) (Icc l u) := by
    intro z hz
    exact (R.hasDerivAt_speedIntegral hf.continuousOn hcI hk
      (hI ⟨le_rfl, hlu.le⟩) (hI hz)).continuousAt.continuousWithinAt
  have hD := D.test_continuousOn_compact hlu.le (G.path_mem_compact R.dual hly hyu hI)
    (scalarSpeedIntegral a b c k l f) hCl
  change (∫ z, scalarSpeedIntegral a b c k l f z ∂D.law) =
    ∫ ω, G.absorbedDiscountOccupation rate (scalarSpeedIntegral a b c k l f) ω ∂P at hD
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
theorem compact_reflected_absorbed_resolvent_cdf
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {y : ℝ} (hly : l < y) (hyu : y < u)
    (G : ScalarCompactHorizonFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) l u y)
    {rate : ℝ} (hRate : 0 < rate) {x : ℝ} (hx : x ∈ Ioo l u) :
    let hcI := hseg (Ioo_subset_Icc_self hc)
    let hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
    (compactReflectedResolventMeasure F R hcI hAl hlu huC hseg hRate x).real (Iic y) =
      (G.absorbedResolventLaw R.dual hly hyu hI hRate).law.real (Ici x) := by
  let hcI := hseg (Ioo_subset_Icc_self hc)
  let hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  let J := Ioo l u
  let μ := volume.restrict J
  let m := scalarSpeedDensity a b c 1
  let ν := compactReflectedResolventMeasure F R hcI hAl hlu huC hseg hRate
  let D := G.absorbedResolventLaw R.dual hly hyu hI hRate
  let : IsFiniteMeasure D.law := D.finite
  let U (z : ℝ) := (ν z).real (Iic y)
  let V (z : ℝ) := D.law.real (Ici z)
  let M := (scalarResolventTimeMeasure rate).real univ
  have h₁ : (0 : ℝ) < 1 := by norm_num
  obtain ⟨L, hL⟩ := compactReflectedResolventMeasure_Iic_lipschitz F R hc hAl hlu huC hseg hRate
  have hU : ContinuousOn U J := (hL y).continuousOn.mono Ioo_subset_Icc_self
  have hV : ContinuousOn V J := fun z hz =>
    (measureReal_Ici_continuousAt_of_singleton_zero D.law
      (G.absorbedResolventLaw_singleton_interior R.dual hly hyu hI hRate hz)).continuousWithinAt
  have hUB (z : ℝ) (hz : z ∈ J) : U z ≤ M := by
    let : IsFiniteMeasure (ν z) := compactReflectedResolventMeasure_isFinite F R hcI hAl hlu huC hseg hRate z
    calc
      U z ≤ (ν z).real univ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = M := congrArg ENNReal.toReal
        (compactReflectedResolventMeasure_mass F R hcI hAl hlu huC hseg hRate (Ioo_subset_Icc_self hz))
  have hVB (z : ℝ) : V z ≤ M := by
    calc
      V z ≤ D.law.real univ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = M := congrArg ENNReal.toReal D.mass
  have hm := (R.speedDensity_continuousOn hcI h₁).mono hI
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
      mul_nonneg (R.speedDensity_pos h₁ (hI (Ioo_subset_Icc_self hz))).le ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
  have hTest (f : C_c(ℝ, ℝ)) :
      (∫ z, f z ∂μU) = ∫ z, (m z * V z) * f z ∂μ := by
    rw [hMeas f]
    have h := compact_reflected_absorbed_resolvent_threshold_tests F R hc hAl hlu huC hseg
      hly hyu G h₁ hRate f f.continuous
    change (∫ z in l..u, m z * f z * U z) = ∫ z in l..u, m z * f z * V z at h
    rw [intervalIntegral.integral_of_le hlu.le, intervalIntegral.integral_of_le hlu.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
    calc
      _ = ∫ z, m z * f z * U z ∂μ := integral_congr_ae (Eventually.of_forall fun z => mul_right_comm _ _ _)
      _ = ∫ z, m z * f z * V z ∂μ := h
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => mul_right_comm _ _ _)
  obtain ⟨_, he⟩ := measure_identification_of_signed_compact_tests μU μ (fun z => m z * V z) hiV hTest
  have he' := (withDensity_eq_iff_of_sigmaFinite
    (show AEMeasurable (fun z => ENNReal.ofReal (m z * U z)) μ from hiU.aemeasurable.ennreal_ofReal)
    (show AEMeasurable (fun z => ENNReal.ofReal (m z * V z)) μ from hiV.aemeasurable.ennreal_ofReal)).mp he
  have hAE : U =ᵐ[μ] V := by
    filter_upwards [he', ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with z hz hJz
    have hpos : 0 < m z := R.speedDensity_pos h₁ (hI (Ioo_subset_Icc_self hJz))
    have hez := congrArg ENNReal.toReal hz
    have hU₀ : 0 ≤ m z * U z := mul_nonneg hpos.le ENNReal.toReal_nonneg
    have hV₀ : 0 ≤ m z * V z := mul_nonneg hpos.le ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal hU₀, ENNReal.toReal_ofReal hV₀] at hez
    exact mul_left_cancel₀ hpos.ne' hez
  exact Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo hU hV hx

end InterlacingDiffusions.Stochastic
