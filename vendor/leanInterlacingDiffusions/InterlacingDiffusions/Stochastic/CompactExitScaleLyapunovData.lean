module

public import InterlacingDiffusions.Analysis.ScalarDiffusionSmoothStep
public import InterlacingDiffusions.Stochastic.CompactExitScaleBoundary
import Mathlib.Tactic

/-! Source-scale linear-tail Lyapunov functions. Their generator is supported
in one fixed interior transition interval under exact regularity (R). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
namespace InterlacingDiffusions

def scalarWeightedScalePrimitive (a b : ℝ → ℝ) (c k q : ℝ) (H : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in q..z, scalarScaleDensity a b c k y*H y

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem hasDerivAt_weightedScalePrimitive {c q z : ℝ} (hc : c ∈ I) (hq : q ∈ I) (hz : z ∈ I)
    (k : ℝ) (H : ℝ → ℝ) (hH : Continuous H) :
    HasDerivAt (scalarWeightedScalePrimitive a b c k q H) (scalarScaleDensity a b c k z*H z) z := by
  have hh := (R.scaleDensity_continuousOn hc k).mul hH.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((hh.mono (R.ordConnected.uIcc_subset hq hz)).intervalIntegrable)
    (hh.stronglyMeasurableAtFilter R.isOpen z hz) (hh.continuousAt (R.isOpen.mem_nhds hz))

theorem weightedScalePrimitive_contDiffOn {c q : ℝ} (hc : c ∈ I) (hq : q ∈ I)
    (k : ℝ) (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H) :
    ContDiffOn ℝ 2 (scalarWeightedScalePrimitive a b c k q H) I := by
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen R.isOpen]
  refine ⟨fun z hz => (R.hasDerivAt_weightedScalePrimitive hc hq hz k H hH.continuous).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  apply ((R.scaleDensity_contDiffOn hc k).mul hH.contDiffOn).congr
  intro z hz
  exact (R.hasDerivAt_weightedScalePrimitive hc hq hz k H hH.continuous).deriv

theorem weightedScalePrimitive_generator {c q z : ℝ} (hc : c ∈ I) (hq : q ∈ I) (hz : z ∈ I)
    (k : ℝ) (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H) :
    scalarDiffusionGenerator a b (scalarWeightedScalePrimitive a b c k q H) z =
      a z*scalarScaleDensity a b c k z*deriv H z := by
  have hd : deriv (scalarWeightedScalePrimitive a b c k q H) =ᶠ[𝓝 z]
      fun y => scalarScaleDensity a b c k y*H y := by
    filter_upwards [R.isOpen.mem_nhds hz] with y hy
    exact (R.hasDerivAt_weightedScalePrimitive hc hq hy k H hH.continuous).deriv
  have hHder : HasDerivAt H (deriv H z) z := (hH.differentiable (by norm_num) z).hasDerivAt
  have hm : HasDerivAt (fun y => scalarScaleDensity a b c k y*H y)
      ((-(b z/a z)*scalarScaleDensity a b c k z)*H z+scalarScaleDensity a b c k z*deriv H z) z := by
    simpa only [Pi.mul_apply] using! (R.hasDerivAt_scaleDensity hc hz k).mul hHder
  rw [scalarDiffusionGenerator,hd.deriv_eq,hm.deriv,
    (R.hasDerivAt_weightedScalePrimitive hc hq hz k H hH.continuous).deriv]
  field_simp [(R.positive z hz).ne']
  <;> ring

end ScalarDiffusionRegularOn

def scalarLowerScaleLyapunov (a b : ℝ → ℝ) (c k p q : ℝ) : ℝ → ℝ :=
  scalarWeightedScalePrimitive a b c k q (fun y => scalarSmoothStep p q y-1)

def scalarUpperScaleLyapunov (a b : ℝ → ℝ) (c k p q : ℝ) : ℝ → ℝ :=
  scalarWeightedScalePrimitive a b c k p (scalarSmoothStep p q)

/-- Both linear-tail scale cutoffs are nonnegative, including outside I. -/
theorem scalarScaleLyapunov_nonneg {a b : ℝ → ℝ} {c k p q : ℝ}
    (hk : 0 < k) (hpq : p < q) (z : ℝ) :
    0 ≤ scalarLowerScaleLyapunov a b c k p q z ∧
      0 ≤ scalarUpperScaleLyapunov a b c k p q z := by
  constructor
  · unfold scalarLowerScaleLyapunov scalarWeightedScalePrimitive
    by_cases hzq : z ≤ q
    · rw [intervalIntegral.integral_symm]
      have hh : 0 ≤ ∫ y in z..q, -(scalarScaleDensity a b c k y*(scalarSmoothStep p q y-1)) :=
        intervalIntegral.integral_nonneg hzq (fun y _ => neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (scalarScaleDensity_pos a b c hk y).le
            (sub_nonpos.mpr (Real.smoothTransition.le_one _))))
      simpa only [intervalIntegral.integral_neg] using hh
    · have he : (∫ y in q..z, scalarScaleDensity a b c k y*(scalarSmoothStep p q y-1)) = 0 := by
        calc
          _ = ∫ y in q..z, (0 : ℝ) := intervalIntegral.integral_congr (fun y hy => by
            rw [uIcc_of_le (le_of_not_ge hzq)] at hy
            rw [scalarSmoothStep_one hpq hy.1,sub_self,mul_zero])
          _ = 0 := by simp
      exact he.symm.le
  · unfold scalarUpperScaleLyapunov scalarWeightedScalePrimitive
    by_cases hpz : p ≤ z
    · exact intervalIntegral.integral_nonneg hpz (fun y _ =>
        mul_nonneg (scalarScaleDensity_pos a b c hk y).le (Real.smoothTransition.nonneg _))
    · have he : (∫ y in p..z, scalarScaleDensity a b c k y*scalarSmoothStep p q y) = 0 := by
        calc
          _ = ∫ y in p..z, (0 : ℝ) := intervalIntegral.integral_congr (fun y hy => by
            rw [uIcc_of_ge (le_of_not_ge hpz)] at hy
            rw [scalarSmoothStep_zero hpq hy.2,mul_zero])
          _ = 0 := by simp
      exact he.symm.le

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem scaleLyapunov_contDiffOn {c p q : ℝ} (hc : c ∈ I) (hp : p ∈ I) (hq : q ∈ I) (k : ℝ) :
    ContDiffOn ℝ 2 (scalarLowerScaleLyapunov a b c k p q) I ∧
      ContDiffOn ℝ 2 (scalarUpperScaleLyapunov a b c k p q) I := by
  exact ⟨R.weightedScalePrimitive_contDiffOn hc hq k _
    ((scalarSmoothStep_contDiff p q).of_le (by norm_num) |>.sub contDiff_const),
    R.weightedScalePrimitive_contDiffOn hc hp k _ ((scalarSmoothStep_contDiff p q).of_le (by norm_num))⟩

theorem scaleLyapunov_generator {c p q z : ℝ} (hc : c ∈ I) (hp : p ∈ I) (hq : q ∈ I)
    (hz : z ∈ I) (k : ℝ) :
    scalarDiffusionGenerator a b (scalarLowerScaleLyapunov a b c k p q) z =
      a z*scalarScaleDensity a b c k z*deriv (scalarSmoothStep p q) z ∧
    scalarDiffusionGenerator a b (scalarUpperScaleLyapunov a b c k p q) z =
      a z*scalarScaleDensity a b c k z*deriv (scalarSmoothStep p q) z := by
  have hs : ContDiff ℝ 1 (scalarSmoothStep p q) := (scalarSmoothStep_contDiff p q).of_le (by norm_num)
  constructor
  · rw [scalarLowerScaleLyapunov,R.weightedScalePrimitive_generator hc hq hz k _ (hs.sub contDiff_const)]
    rw [(hs.differentiable (by norm_num) z).hasDerivAt.sub_const (1 : ℝ) |>.deriv]
  · exact R.weightedScalePrimitive_generator hc hp hz k _ hs

theorem scaleLyapunov_generator_bounded {c p q : ℝ} (hc : c ∈ I) (hpq : p < q)
    (hp : p ∈ I) (hq : q ∈ I) (k : ℝ) :
    ∃ C : ℝ≥0, ∀ z ∈ I,
      ‖scalarDiffusionGenerator a b (scalarLowerScaleLyapunov a b c k p q) z‖ ≤ (C : ℝ) ∧
      ‖scalarDiffusionGenerator a b (scalarUpperScaleLyapunov a b c k p q) z‖ ≤ (C : ℝ) := by
  have hds : Continuous (deriv (scalarSmoothStep p q)) := by
    simpa only [iteratedDeriv_one] using (scalarSmoothStep_contDiff p q).continuous_iteratedDeriv 1 (by norm_num)
  have hcont := (R.diffusion.continuousOn.mul (R.scaleDensity_continuousOn hc k)).mul hds.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono (R.ordConnected.out hp hq))
  refine ⟨Real.toNNReal D,?_⟩
  intro z hz
  rw [(R.scaleLyapunov_generator hc hp hq hz k).1,(R.scaleLyapunov_generator hc hp hq hz k).2]
  have hh : ‖a z*scalarScaleDensity a b c k z*deriv (scalarSmoothStep p q) z‖ ≤ (Real.toNNReal D : ℝ) := by
    by_cases hm : z ∈ Icc p q
    · exact (hD z hm).trans (Real.le_coe_toNNReal D)
    · rw [(scalarSmoothStep_jets_zero_off_segment hpq hm).1,mul_zero,norm_zero]
      exact (Real.toNNReal D).coe_nonneg
  exact ⟨hh,hh⟩

/-- Toward the lower end the genuine Lyapunov grows at least as fast as
negative source scale, with a nonnegative fixed transition constant. -/
theorem lowerScaleLyapunov_tail {c k p q z : ℝ} (hc : c ∈ I) (hp : p ∈ I) (hq : q ∈ I)
    (hz : z ∈ I) (hk : 0 < k) (hpq : p < q) (hzp : z ≤ p) :
    scalarScalePrimitive a b c k p-scalarScalePrimitive a b c k z ≤
      scalarLowerScaleLyapunov a b c k p q z := by
  let H := fun y => scalarScaleDensity a b c k y*(scalarSmoothStep p q y-1)
  have hcont : ContinuousOn H I := (R.scaleDensity_continuousOn hc k).mul
    (((scalarSmoothStep_contDiff p q).continuous.sub continuous_const).continuousOn)
  have hqp : IntervalIntegrable H volume q p := (hcont.mono (R.ordConnected.uIcc_subset hq hp)).intervalIntegrable
  have hpz : IntervalIntegrable H volume p z := (hcont.mono (R.ordConnected.uIcc_subset hp hz)).intervalIntegrable
  have hsint : IntervalIntegrable (scalarScaleDensity a b c k) volume p z :=
    ((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hp hz)).intervalIntegrable
  have he : (∫ y in p..z, H y) = scalarScalePrimitive a b c k p-scalarScalePrimitive a b c k z := by
    calc
      _ = ∫ y in p..z, -scalarScaleDensity a b c k y := intervalIntegral.integral_congr (fun y hy => by
        rw [uIcc_of_ge hzp] at hy
        simp only [H,scalarSmoothStep_zero hpq hy.2,zero_sub,mul_neg,mul_one])
      _ = -(scalarScalePrimitive a b c k z-scalarScalePrimitive a b c k p) := by
        rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y hy => R.hasDerivAt_scalePrimitive hc (R.ordConnected.uIcc_subset hp hz hy) k) hsint]
      _ = _ := by ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals hqp hpz
  change (∫ y in q..p, H y)+(∫ y in p..z,H y) = (∫ y in q..z,H y) at hadd
  change _ ≤ ∫ y in q..z, H y
  rw [← hadd,he]
  have hn := (scalarScaleLyapunov_nonneg (a := a) (b := b) (c := c) hk hpq p).1
  change 0 ≤ ∫ y in q..p,H y at hn
  linarith

/-- The upper tail has the analogous actual source-scale growth. -/
theorem upperScaleLyapunov_tail {c k p q z : ℝ} (hc : c ∈ I) (hp : p ∈ I) (hq : q ∈ I)
    (hz : z ∈ I) (hk : 0 < k) (hpq : p < q) (hqz : q ≤ z) :
    scalarScalePrimitive a b c k z-scalarScalePrimitive a b c k q ≤
      scalarUpperScaleLyapunov a b c k p q z := by
  let H := fun y => scalarScaleDensity a b c k y*scalarSmoothStep p q y
  have hcont : ContinuousOn H I := (R.scaleDensity_continuousOn hc k).mul
    (scalarSmoothStep_contDiff p q).continuous.continuousOn
  have hpq' : IntervalIntegrable H volume p q := (hcont.mono (R.ordConnected.uIcc_subset hp hq)).intervalIntegrable
  have hqz' : IntervalIntegrable H volume q z := (hcont.mono (R.ordConnected.uIcc_subset hq hz)).intervalIntegrable
  have hsint : IntervalIntegrable (scalarScaleDensity a b c k) volume q z :=
    ((R.scaleDensity_continuousOn hc k).mono (R.ordConnected.uIcc_subset hq hz)).intervalIntegrable
  have he : (∫ y in q..z, H y) = scalarScalePrimitive a b c k z-scalarScalePrimitive a b c k q := by
    calc
      _ = ∫ y in q..z, scalarScaleDensity a b c k y := intervalIntegral.integral_congr (fun y hy => by
        rw [uIcc_of_le hqz] at hy
        simp only [H,scalarSmoothStep_one hpq hy.1,mul_one])
      _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => R.hasDerivAt_scalePrimitive hc (R.ordConnected.uIcc_subset hq hz hy) k) hsint
  have hadd := intervalIntegral.integral_add_adjacent_intervals hpq' hqz'
  change (∫ y in p..q,H y)+(∫ y in q..z,H y) = (∫ y in p..z,H y) at hadd
  change _ ≤ ∫ y in p..z,H y
  rw [← hadd,he]
  have hn := (scalarScaleLyapunov_nonneg (a := a) (b := b) (c := c) hk hpq q).2
  change 0 ≤ ∫ y in p..q,H y at hn
  linarith

end ScalarDiffusionRegularOn
end InterlacingDiffusions
