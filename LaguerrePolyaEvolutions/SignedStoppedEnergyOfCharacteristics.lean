module

public import LaguerrePolyaEvolutions.SignedStoppedSizeBound
public import LaguerrePolyaEvolutions.SignedHorizonEnvelope
import LaguerrePolyaEvolutions.SignedJetItoData
import LaguerrePolyaEvolutions.SignedTraceSquareMartingale
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-! The stopped expectation estimates of (28) from the signed size
characteristics (26)–(27). The expectation retains the original initial cutoff
and the stopping time is the same amplitude exit used in the moment bound. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology
open GLNSpde GLNSpde.Draft

namespace LaguerrePolyaEvolutions

private theorem norm_le_prefixNorm (p : Path ℝ) {t s : Time} (hs : s ≤ t) :
    ‖p s‖ ≤ prefixNorm t p :=
  le_of_not_gt fun h => (lt_irrefl _) ((prefixNorm_lt_iff.mp h) s hs)

private theorem prefixNorm_le (p : Path ℝ) (t : Time) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ≤ t, ‖p s‖ ≤ C) : prefixNorm t p ≤ C := by
  let : CompactSpace (Icc (0 : Time) t) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (ContinuousMap.norm_le _ hC).mpr fun s => h s.1 s.2.2

private theorem prefixNorm_nonneg (p : Path ℝ) (t : Time) : 0 ≤ prefixNorm t p := by
  unfold prefixNorm
  exact norm_nonneg _

/-- The supremum on a continuous path prefix varies continuously in the horizon. -/
theorem continuous_prefixNorm_horizon (p : Path ℝ) : Continuous (fun t : Time => prefixNorm t p) := by
  let I := Icc (0 : Time) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let U (t : Time) : C(I, ℝ) :=
    ⟨fun s => p (t * s.1), p.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hU : Continuous U := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact p.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have heq (t : Time) : prefixNorm t p = ‖U t‖ := by
    apply le_antisymm
    · apply prefixNorm_le p t (norm_nonneg _)
      intro s hs
      by_cases ht : t = 0
      · have hs0 : s = 0 := le_antisymm (ht ▸ hs) bot_le
        simpa only [U, ContinuousMap.coe_mk, mul_zero, hs0] using
          (U t).norm_coe_le_norm (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I)
      · have ht' : 0 < t := pos_iff_ne_zero.mpr ht
        let q : I := ⟨s / t, ⟨bot_le, (div_le_one ht').mpr hs⟩⟩
        have hq : t * q.1 = s := by
          simp only [q, mul_comm t, div_mul_cancel₀ _ ht]
        simpa only [U, ContinuousMap.coe_mk, hq] using (U t).norm_coe_le_norm q
    · apply (ContinuousMap.norm_le _ (prefixNorm_nonneg p t)).mpr
      intro s
      exact norm_le_prefixNorm p (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left s.2.2 (show (0 : Time) ≤ t from bot_le))
  simpa only [heq] using hU.norm

private theorem measurable_stoppedRealPath_of_family {Ω : Type} [MeasurableSpace Ω]
    {p : Ω → Path ℝ} (hp : Measurable p) {σ : Ω → Time} (hσ : Measurable σ) :
    Measurable (fun ω => stoppedRealPath (p ω) (σ ω)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact continuous_eval.measurable.comp (hp.prodMk (measurable_const.min hσ))

private theorem measurable_signedSizeExit_of_characteristics {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) : Measurable (signedSizeExit X n) := by
  have hstop := isStoppingTime_signedSizeExit X h.adapted n
  have hc : Measurable (fun ω => (signedSizeExit X n ω : WithTop Time)) :=
    (hstop.measurable_of_le
      (fun ω => WithTop.coe_le_coe.mpr (amplitudeExit_le (signedSizePath (X ω)) n))).mono (F.le n) le_rfl
  simpa only [comp_def, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
    WithTop.measurable_untopA.comp hc

private theorem signedSize_at_most_exit {Ω : Type} (X : Ω → Path E) (n : ℕ)
    (ω : Ω) {t : Time} (hpos : 0 < signedSizeExit X n ω) (ht : t ≤ signedSizeExit X n ω) :
    signedSize (X ω t) ≤ n :=
  (Real.le_norm_self _).trans (amplitudeExit_through (signedSizePath (X ω)) n hpos ht)

private theorem norm_timeIntegral_le_of_bound {f : Time → ℝ} {t : Time} {C : ℝ}
    (h : ∀ s ≤ t, ‖f s‖ ≤ C) : ‖timeIntegral f t‖ ≤ C * (t : ℝ) := by
  rw [timeIntegral]
  simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := C)
      (f := fun r : ℝ => f r.toNNReal) (fun r hr => by
        rw [uIoc_of_le t.coe_nonneg] at hr
        exact h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))

private theorem signedSizeGrowthConstant_nonneg (a b : ℝ) : 0 ≤ signedSizeGrowthConstant a b := by
  unfold signedSizeGrowthConstant
  positivity

private theorem norm_signedSizeDriftIntegralPath_le {Ω : Type} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (ω : Ω) {t : Time} (ht : t ≤ signedSizeExit X n ω) :
    ‖signedSizeDriftIntegralPath a b (X ω) t‖ ≤
      signedSizeGrowthConstant a b * (1 + (n : ℝ)) * n := by
  have hC := signedSizeGrowthConstant_nonneg a b
  by_cases hpos : 0 < signedSizeExit X n ω
  · change ‖timeIntegral (fun r => signedSizeDrift a b (X ω r)) t‖ ≤ _
    have htn : (t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ht.trans (amplitudeExit_le (signedSizePath (X ω)) n)
    refine (norm_timeIntegral_le_of_bound fun r hr => ?_).trans
      (mul_le_mul_of_nonneg_left htn (by positivity))
    rw [Real.norm_eq_abs]
    exact (signedSizeCharacteristics_drift_bound a b (X ω r)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (signedSize_at_most_exit X n ω hpos (hr.trans ht))) hC)
  · have ht0 : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simp only [ht0, signedSizeDriftIntegralPath, ContinuousMap.coe_mk, timeIntegral,
      intervalIntegral.integral_same, NNReal.coe_zero, norm_zero]
    positivity

private theorem norm_signedSizeResidual_before_le {Ω : Type} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (ω : Ω) {t : Time} (ht : t ≤ signedSizeExit X n ω) :
    ‖signedSizeResidual a b X t ω‖ ≤
      2 * (n : ℝ) + signedSizeGrowthConstant a b * (1 + (n : ℝ)) * n := by
  have hC := signedSizeGrowthConstant_nonneg a b
  by_cases hpos : 0 < signedSizeExit X n ω
  · have ht' := signedSize_at_most_exit X n ω hpos ht
    have h0' := signedSize_at_most_exit X n ω (t := 0) hpos bot_le
    have hd := norm_signedSizeDriftIntegralPath_le a b X n ω ht
    unfold signedSizeResidual
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add
      ((norm_sub_le _ _).trans (by
        rw [Real.norm_of_nonneg (signedSize_nonneg (X ω t)),
          Real.norm_of_nonneg (signedSize_nonneg (X ω 0))]
        linarith)) hd
  · have ht0 : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simp only [ht0, signedSizeResidual, sub_self, timeIntegral, NNReal.coe_zero,
      intervalIntegral.integral_same, norm_zero]
    positivity

private theorem continuous_signedSizeDrift (a b : ℝ) : Continuous (signedSizeDrift a b) :=
  (continuous_const.add (continuous_signedGamma.const_mul _)).add (continuous_signedSize.const_mul _)

/-- The stopped residual is a true martingale, uniformly bounded on every sample,
including a zero exit caused by an initially large state. -/
theorem SignedSizeCharacteristics.stoppedResidual_martingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) :
    Martingale (fun t ω => stoppedRealPath (signedSizeResidualPath a b (X ω))
      (signedSizeExit X n ω) t) F (P : Measure Ω) := by
  have ha : StronglyAdapted F (signedSizeResidual a b X) :=
    coordinateResidual_stronglyAdapted h.adapted signedSize (signedSizeDrift a b)
      continuous_signedSize (continuous_signedSizeDrift a b)
  have hc (ω : Ω) : Continuous (fun t => signedSizeResidual a b X t ω) :=
    (signedSizeResidualPath a b (X ω)).continuous
  have hm := martingale_stoppedLocal_of_uniformBound ha hc h.residual_local
    (isStoppingTime_signedSizeExit X h.adapted n)
    (2 * (n : ℝ) + signedSizeGrowthConstant a b * (1 + (n : ℝ)) * n)
    (fun ω t ht => norm_signedSizeResidual_before_le a b X n ω (WithTop.coe_le_coe.mp ht))
  have he : stoppedProcess (signedSizeResidual a b X) (fun ω => (signedSizeExit X n ω : WithTop Time)) =
      (fun t ω => stoppedRealPath (signedSizeResidualPath a b (X ω)) (signedSizeExit X n ω) t) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
    rfl
  rwa [← he]

/-- The deterministic size bracket density is nonnegative at every signed state. -/
theorem signedSizeCovariance_re_nonneg (g : E) : 0 ≤ (signedSizeCovarianceCoefficient g).re := by
  rw [signedSizeCovarianceCoefficient_eq, Complex.ofReal_re]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (signedGaussian_nonneg g)) (sq_nonneg _))
    (mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _))

private theorem norm_signedSizeBracketIntegral_before_le {Ω : Type}
    (X : Ω → Path E) (n : ℕ) (ω : Ω) {t : Time} (ht : t ≤ signedSizeExit X n ω) :
    ‖timeIntegral (fun r => (signedSizeCovarianceCoefficient (X ω r)).re) t‖ ≤
      16 * (n : ℝ) ^ 2 * n := by
  by_cases hpos : 0 < signedSizeExit X n ω
  · have htn : (t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ht.trans (amplitudeExit_le (signedSizePath (X ω)) n)
    refine (norm_timeIntegral_le_of_bound fun r hr => ?_).trans
      (mul_le_mul_of_nonneg_left htn (by positivity))
    rw [Real.norm_of_nonneg (signedSizeCovariance_re_nonneg (X ω r))]
    apply (signedSizeCharacteristics_bracket_bound (X ω r)).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (signedSize_nonneg (X ω r))
        (signedSize_at_most_exit X n ω hpos (hr.trans ht)) 2) (by norm_num)
  · have ht0 : t = 0 := eq_zero_of_nonpos (ht.trans (le_of_not_gt hpos))
    simp only [ht0, timeIntegral, NNReal.coe_zero, intervalIntegral.integral_same, norm_zero]
    positivity

private theorem measurable_stoppedShiftedSignedSize {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) :
    Measurable (fun ω => stoppedRealPath (shiftedSignedSizePath (X ω)) (signedSizeExit X n ω)) := by
  have hc : Continuous shiftedSignedSizePath :=
    ContinuousMap.continuous_postcomp (⟨fun g : E => 1 + signedSize g,
      continuous_const.add continuous_signedSize⟩ : C(E, ℝ))
  exact measurable_stoppedRealPath_of_family (hc.measurable.comp h.measurable)
    (measurable_signedSizeExit_of_characteristics h n)

private theorem measurable_stoppedSignedDriftIntegral {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) :
    Measurable (fun ω => stoppedRealPath (signedSizeDriftIntegralPath a b (X ω)) (signedSizeExit X n ω)) := by
  have hp : Measurable (signedSizeDriftIntegralPath a b ∘ X) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (((continuous_path_timeIntegral (continuous_signedSizeDrift a b)).comp
      (continuous_id.prodMk continuous_const)).measurable.comp h.measurable)
  exact measurable_stoppedRealPath_of_family hp (measurable_signedSizeExit_of_characteristics h n)

private theorem measurable_signedSizeStoppedSupSquare {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ) (t : Time) :
    Measurable (signedSizeStoppedSupSquare X n t) :=
  ((continuous_prefixNorm t).measurable.comp (measurable_stoppedShiftedSignedSize h n)).pow_const 2

private theorem continuous_signedSizeStoppedSupSquare {Ω : Type}
    (X : Ω → Path E) (n : ℕ) (ω : Ω) : Continuous (fun t => signedSizeStoppedSupSquare X n t ω) :=
  (continuous_prefixNorm_horizon _).pow 2

private theorem norm_signedSizeStoppedSupSquare_le {Ω : Type} {X : Ω → Path E}
    {K n : ℕ} {ω : Ω} (hω : ω ∈ signedInitialSizeCutoff X K) (t : Time) :
    ‖signedSizeStoppedSupSquare X n t ω‖ ≤ (1 + (max K n : ℕ) : ℝ) ^ 2 := by
  let p := stoppedRealPath (shiftedSignedSizePath (X ω)) (signedSizeExit X n ω)
  have hbound : prefixNorm t p ≤ 1 + (max K n : ℕ) := by
    apply prefixNorm_le p t (by positivity)
    intro r _
    change ‖1 + signedSize (X ω (min r (signedSizeExit X n ω)))‖ ≤ _
    rw [Real.norm_of_nonneg (by linarith [signedSize_nonneg (X ω (min r (signedSizeExit X n ω)))])]
    apply add_le_add le_rfl
    by_cases hpos : 0 < signedSizeExit X n ω
    · exact (signedSize_at_most_exit X n ω hpos (min_le_right _ _)).trans
        (Nat.cast_le.mpr (le_max_right K n))
    · have hz : signedSizeExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt hpos)
      rw [hz, min_eq_right (show (0 : Time) ≤ r from bot_le)]
      exact (show signedSize (X ω 0) ≤ (K : ℝ) from hω).trans
        (Nat.cast_le.mpr (le_max_left K n))
  change ‖prefixNorm t p ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (prefixNorm_nonneg _ _) hbound 2

private theorem signedSizeStoppedMoment_integrable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) (t : Time) :
    Integrable (signedSizeStoppedSupSquare X n t)
      ((P : Measure Ω).restrict (signedInitialSizeCutoff X K)) := by
  have hA : MeasurableSet (signedInitialSizeCutoff X K) :=
    F.le 0 _ (signedInitialSizeCutoff_measurable (h.adapted 0) K)
  apply Integrable.of_bound (measurable_signedSizeStoppedSupSquare h n t).aestronglyMeasurable
    ((1 + (max K n : ℕ) : ℝ) ^ 2)
  exact (ae_restrict_mem hA).mono fun _ hω => norm_signedSizeStoppedSupSquare_le hω t

private theorem continuous_signedSizeStoppedMoment {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) :
    Continuous (fun t : ℝ => signedSizeStoppedSecondMoment (P : Measure Ω)
      (signedInitialSizeCutoff X K) X n t.toNNReal) := by
  have hA : MeasurableSet (signedInitialSizeCutoff X K) :=
    F.le 0 _ (signedInitialSizeCutoff_measurable (h.adapted 0) K)
  apply continuous_of_dominated (bound := fun _ => (1 + (max K n : ℕ) : ℝ) ^ 2)
  · intro t
    exact (measurable_signedSizeStoppedSupSquare h n t.toNNReal).aestronglyMeasurable
  · intro t
    exact (ae_restrict_mem hA).mono fun _ hω => norm_signedSizeStoppedSupSquare_le hω t.toNNReal
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => (continuous_signedSizeStoppedSupSquare X n ω).comp
      continuous_real_toNNReal

private theorem intervalIntegral_swap_of_bounded {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {f : ℝ × Ω → ℝ} (hf : StronglyMeasurable f)
    {C : ℝ} (hb : ∀ r : ℝ, ∀ᵐ ω ∂ν, ‖f (r, ω)‖ ≤ C) (t : Time) :
    Integrable (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), f (r, ω)) ν ∧
    (∫ ω, (∫ r in (0 : ℝ)..(t : ℝ), f (r, ω)) ∂ν) =
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ ω, f (r, ω) ∂ν := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hm : MeasurableSet {q : ℝ × Ω | ‖f q‖ ≤ C} :=
    measurableSet_le hf.measurable.norm measurable_const
  have hfae : ∀ᵐ q ∂μ.prod ν, ‖f q‖ ≤ C :=
    (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν) hm).mpr (ae_of_all μ hb)
  have hi : Integrable f (μ.prod ν) :=
    Integrable.of_bound hf.aestronglyMeasurable C hfae
  constructor
  · rw [show (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), f (r, ω)) = fun ω => ∫ r, f (r, ω) ∂μ by
      funext ω
      exact intervalIntegral.integral_of_le t.coe_nonneg]
    exact hi.integral_prod_right
  · have hi' : Integrable f ((volume.restrict (uIoc (0 : ℝ) (t : ℝ))).prod ν) := by
      rwa [uIoc_of_le t.coe_nonneg]
    exact (intervalIntegral_integral_swap (f := fun r ω => f (r, ω)) hi').symm

set_option maxHeartbeats 550000 in
set_option maxSynthPendingDepth 4 in
private theorem signedSizeStoppedMoment_integral_swap {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) (t : Time) :
    IntegrableOn (fun ω => timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t)
      (signedInitialSizeCutoff X K) (P : Measure Ω) ∧
    (∫ ω in signedInitialSizeCutoff X K,
      timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t ∂(P : Measure Ω)) =
        timeIntegral (signedSizeStoppedSecondMoment (P : Measure Ω)
          (signedInitialSizeCutoff X K) X n) t := by
  let A := signedInitialSizeCutoff X K
  let ν := (P : Measure Ω).restrict A
  let f (z : ℝ × Ω) := signedSizeStoppedSupSquare X n z.1.toNNReal z.2
  have hA : MeasurableSet A := F.le 0 _ (signedInitialSizeCutoff_measurable (h.adapted 0) K)
  have hj : StronglyMeasurable (uncurry (signedSizeStoppedSupSquare X n)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := signedSizeStoppedSupSquare X n)
      (continuous_signedSizeStoppedSupSquare X n)
      (fun q => (measurable_signedSizeStoppedSupSquare h n q).stronglyMeasurable)
  have hmap : Measurable (fun z : ℝ × Ω => (z.1.toNNReal, z.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hf : StronglyMeasurable f := by
    change StronglyMeasurable
      (uncurry (signedSizeStoppedSupSquare X n) ∘ (fun z : ℝ × Ω => (z.1.toNNReal, z.2)))
    exact hj.comp_measurable hmap
  have hb (r : ℝ) : ∀ᵐ ω ∂ν, ‖f (r, ω)‖ ≤ (1 + (max K n : ℕ) : ℝ) ^ 2 :=
    (ae_restrict_mem (μ := (P : Measure Ω)) hA).mono
      (fun ω hω => norm_signedSizeStoppedSupSquare_le (n := n) hω r.toNNReal)
  exact intervalIntegral_swap_of_bounded ν (f := f) hf hb t

private theorem signedSizeStoppedDrift_integrable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) (t : Time) :
    Integrable (fun ω => (prefixNorm t (stoppedRealPath (signedSizeDriftIntegralPath a b (X ω))
      (signedSizeExit X n ω)))^2) ((P : Measure Ω).restrict (signedInitialSizeCutoff X K)) := by
  have hm := ((continuous_prefixNorm t).measurable.comp (measurable_stoppedSignedDriftIntegral h n)).pow_const 2
  let C := signedSizeGrowthConstant a b * (1 + (n : ℝ)) * n
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (signedSizeGrowthConstant_nonneg a b) (by positivity)) (Nat.cast_nonneg _)
  refine Integrable.of_bound hm.aestronglyMeasurable (C ^ 2) (Eventually.of_forall fun ω => ?_)
  let p := stoppedRealPath (signedSizeDriftIntegralPath a b (X ω)) (signedSizeExit X n ω)
  have hp := prefixNorm_le p t hC fun q _ =>
    norm_signedSizeDriftIntegralPath_le a b X n ω (min_le_right q (signedSizeExit X n ω))
  change ‖prefixNorm t p ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (prefixNorm_nonneg _ _) hp 2

private theorem timeIntegral_mono_nonneg {f : Time → ℝ} (hf : Continuous f)
    (h0 : ∀ q, 0 ≤ f q) {s t : Time} (hst : s ≤ t) :
    timeIntegral f s ≤ timeIntegral f t := by
  let g (r : ℝ) := f r.toNNReal
  have hg : Continuous g := hf.comp continuous_real_toNNReal
  have ha : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := g) ha (fun r _ => h0 r.toNNReal)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (s : ℝ)) (hg.intervalIntegrable (s : ℝ) t)
  change (∫ r in (0 : ℝ)..(s : ℝ), g r) ≤ ∫ r in (0 : ℝ)..(t : ℝ), g r
  linarith

private theorem sq_intervalIntegral_le_of_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ r, 0 ≤ f r) (t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), f r)^2 ≤ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), (f r)^2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hmf : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      (((hf.pow 2).intervalIntegrable (0 : ℝ) (t : ℝ)).1)
  have hmc : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall h0) (Eventually.of_forall fun _ => zero_le_one) hmf hmc
  have hvol : μ.real univ = (t : ℝ) := by
    simp [μ, measureReal_def, Real.volume_Ioc]
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
    ← Real.sqrt_eq_rpow, hvol] at h
  have hsq := pow_le_pow_left₀ (integral_nonneg h0 : 0 ≤ ∫ r, f r ∂μ) h 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun r => sq_nonneg (f r)),
    Real.sq_sqrt t.coe_nonneg, mul_comm] at hsq
  simpa only [intervalIntegral.integral_of_le t.coe_nonneg, μ] using hsq

private theorem shiftedSignedSize_le_stoppedPrefix {Ω : Type} {X : Ω → Path E}
    {n : ℕ} {ω : Ω} {q : Time} (hq : q ≤ signedSizeExit X n ω) :
    1 + signedSize (X ω q) ≤ prefixNorm q
      (stoppedRealPath (shiftedSignedSizePath (X ω)) (signedSizeExit X n ω)) := by
  let p := stoppedRealPath (shiftedSignedSizePath (X ω)) (signedSizeExit X n ω)
  have hp : p q = 1 + signedSize (X ω q) := by
    change 1 + signedSize (X ω (min q (signedSizeExit X n ω))) = _
    rw [min_eq_left hq]
  exact (Real.le_norm_self _).trans (hp ▸ norm_le_prefixNorm p (s := q) le_rfl)

private theorem signedSizeStoppedDrift_path_energy {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (n : ℕ) (ω : Ω) (t : Time) :
    (prefixNorm t (stoppedRealPath (signedSizeDriftIntegralPath a b (X ω))
      (signedSizeExit X n ω))) ^ 2 ≤
      (t : ℝ) * (signedSizeGrowthConstant a b)^2 *
        timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t := by
  let p := stoppedRealPath (shiftedSignedSizePath (X ω)) (signedSizeExit X n ω)
  let d := stoppedRealPath (signedSizeDriftIntegralPath a b (X ω)) (signedSizeExit X n ω)
  let e (q : Time) := prefixNorm q p
  let C := signedSizeGrowthConstant a b
  have he : Continuous e := continuous_prefixNorm_horizon p
  have he₀ (r : Time) : 0 ≤ e r := prefixNorm_nonneg p r
  have hC : 0 ≤ C := signedSizeGrowthConstant_nonneg a b
  have hI₀ : 0 ≤ timeIntegral e t :=
    intervalIntegral.integral_nonneg t.coe_nonneg (fun r _ => he₀ r.toNNReal)
  have hsup : prefixNorm t d ≤ C * timeIntegral e t := by
    apply prefixNorm_le d t (mul_nonneg hC hI₀)
    intro s hs
    let m := min s (signedSizeExit X n ω)
    have hm : m ≤ signedSizeExit X n ω := min_le_right _ _
    have hmt : m ≤ t := (min_le_left _ _).trans hs
    let f (r : ℝ) := signedSizeDrift a b (X ω r.toNNReal)
    let g (r : ℝ) := e r.toNNReal
    have hf : Continuous f := ((continuous_signedSizeDrift a b).comp (X ω).continuous).comp
      continuous_real_toNNReal
    have hg : Continuous g := he.comp continuous_real_toNNReal
    have hcmp : (∫ r in (0 : ℝ)..(m : ℝ), ‖f r‖) ≤
        ∫ r in (0 : ℝ)..(m : ℝ), C * g r := by
      apply intervalIntegral.integral_mono_on m.coe_nonneg (hf.norm.intervalIntegrable 0 m)
        ((hg.const_mul C).intervalIntegrable 0 m)
      intro r hr
      have hrm : r.toNNReal ≤ m := Real.toNNReal_le_iff_le_coe.mpr hr.2
      rw [show ‖f r‖ = |signedSizeDrift a b (X ω r.toNNReal)| from Real.norm_eq_abs _]
      exact (signedSizeCharacteristics_drift_bound a b (X ω r.toNNReal)).trans
        (mul_le_mul_of_nonneg_left (shiftedSignedSize_le_stoppedPrefix (hrm.trans hm)) hC)
    change ‖∫ r in (0 : ℝ)..(m : ℝ), f r‖ ≤ C * timeIntegral e t
    calc
      _ ≤ ∫ r in (0 : ℝ)..(m : ℝ), ‖f r‖ :=
        intervalIntegral.norm_integral_le_integral_norm m.coe_nonneg
      _ ≤ ∫ r in (0 : ℝ)..(m : ℝ), C * g r := hcmp
      _ = C * timeIntegral e m := intervalIntegral.integral_const_mul C g
      _ ≤ _ := mul_le_mul_of_nonneg_left (timeIntegral_mono_nonneg he he₀ hmt) hC
  have hcs := sq_intervalIntegral_le_of_nonneg (he.comp continuous_real_toNNReal)
    (fun r => he₀ r.toNNReal) t
  change (timeIntegral e t)^2 ≤ (t : ℝ) * timeIntegral (fun q => e q ^ 2) t at hcs
  change prefixNorm t d ^ 2 ≤ (t : ℝ) * C ^ 2 * timeIntegral (fun q => e q ^ 2) t
  calc
    _ ≤ (C * timeIntegral e t)^2 := pow_le_pow_left₀ (prefixNorm_nonneg _ _) hsup 2
    _ = C^2 * (timeIntegral e t)^2 := mul_pow _ _ _
    _ ≤ C^2 * ((t : ℝ) * timeIntegral (fun q => e q ^ 2) t) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by ring

private theorem signedSizeStoppedBracket_path_energy {Ω : Type} (X : Ω → Path E)
    (n : ℕ) (ω : Ω) (t : Time)
    (hQ : Continuous (fun g : E => (signedSizeCovarianceCoefficient g).re)) :
    timeIntegral (fun q => (signedSizeCovarianceCoefficient (X ω q)).re)
        (min t (signedSizeExit X n ω)) ≤
      16 * timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t := by
  let m := min t (signedSizeExit X n ω)
  let f (q : Time) := (signedSizeCovarianceCoefficient (X ω q)).re
  let g (q : Time) := signedSizeStoppedSupSquare X n q ω
  have hf : Continuous f := hQ.comp (X ω).continuous
  have hg : Continuous g := continuous_signedSizeStoppedSupSquare X n ω
  have hg₀ (q : Time) : 0 ≤ g q := sq_nonneg _
  have hcmp : timeIntegral f m ≤ 16 * timeIntegral g m := by
    dsimp only [timeIntegral]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on m.coe_nonneg
      ((hf.comp continuous_real_toNNReal).intervalIntegrable 0 m)
      (((hg.comp continuous_real_toNNReal).const_mul 16).intervalIntegrable 0 m)
    intro r hr
    have hq : r.toNNReal ≤ signedSizeExit X n ω :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
    apply (signedSizeCharacteristics_bracket_bound (X ω r.toNNReal)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hs : signedSize (X ω r.toNNReal) ≤ 1 + signedSize (X ω r.toNNReal) := by linarith
    exact pow_le_pow_left₀ (signedSize_nonneg _) (hs.trans (shiftedSignedSize_le_stoppedPrefix hq)) 2
  exact hcmp.trans (mul_le_mul_of_nonneg_left (timeIntegral_mono_nonneg hg hg₀ (min_le_left _ _))
    (by norm_num))

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem signedSizeStoppedSquare_martingale {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (n : ℕ)
    (hQ : Continuous (fun g : E => (signedSizeCovarianceCoefficient g).re)) :
    Martingale (fun t ω =>
      (signedSizeResidualPath a b (X ω) (min t (signedSizeExit X n ω))) ^ 2 -
        timeIntegral (fun q => (signedSizeCovarianceCoefficient (X ω q)).re)
          (min t (signedSizeExit X n ω))) F (P : Measure Ω) := by
  let q (r : Time) (ω : Ω) := (signedSizeCovarianceCoefficient (X ω r)).re
  have hq (r : Time) : StronglyMeasurable[F r] (q r) := by
    have hXr : Measurable[F r] (fun ω => X ω r) := by
      rw [BorelSpace.measurable_eq (α := E)]
      exact h.adapted r
    exact (hQ.measurable.comp hXr).stronglyMeasurable
  have hqp : IsStronglyProgressive F q :=
    (show StronglyAdapted F q from hq).isStronglyProgressive_of_continuous
      (fun ω => hQ.comp (X ω).continuous)
  have hMa : StronglyAdapted F (signedSizeResidual a b X) :=
    coordinateResidual_stronglyAdapted h.adapted signedSize (signedSizeDrift a b)
      continuous_signedSize (continuous_signedSizeDrift a b)
  have ha : StronglyAdapted F (signedSizeSquareResidual a b X) := by
    intro t
    exact (((hMa t).measurable.pow_const 2).stronglyMeasurable).sub
      (stronglyAdapted_timeIntegral_of_progressive hqp t)
  have hMc (ω : Ω) : Continuous (fun t => signedSizeResidual a b X t ω) :=
    (signedSizeResidualPath a b (X ω)).continuous
  have hQc (ω : Ω) : Continuous (fun t => timeIntegral (fun r => q r ω) t) := by
    let f (r : ℝ) := q r.toNNReal ω
    have hf : Continuous f := (hQ.comp (X ω).continuous).comp continuous_real_toNNReal
    have hi (s t : ℝ) : IntervalIntegrable f volume s t := hf.intervalIntegrable s t
    exact (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  have hc (ω : Ω) : Continuous (fun t => signedSizeSquareResidual a b X t ω) := by
    change Continuous (fun t => (signedSizeResidual a b X t ω)^2 - timeIntegral (fun r => q r ω) t)
    exact ((hMc ω).pow 2).sub (hQc ω)
  let C := 2 * (n : ℝ) + signedSizeGrowthConstant a b * (1 + (n : ℝ)) * n
  have hs := martingale_stoppedLocal_of_uniformBound ha hc h.square_residual_local
    (isStoppingTime_signedSizeExit X h.adapted n) (C ^ 2 + 16 * (n : ℝ) ^ 2 * n)
    (fun ω t ht => by
      have ht' : t ≤ signedSizeExit X n ω := WithTop.coe_le_coe.mp ht
      refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_signedSizeBracketIntegral_before_le X n ω ht'))
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_signedSizeResidual_before_le a b X n ω ht') 2)
  have he :
      stoppedProcess (signedSizeSquareResidual a b X) (fun ω => (signedSizeExit X n ω : WithTop Time)) =
        (fun t ω => (signedSizeResidualPath a b (X ω) (min t (signedSizeExit X n ω))) ^ 2 -
          timeIntegral (fun q => (signedSizeCovarianceCoefficient (X ω q)).re)
            (min t (signedSizeExit X n ω))) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
    rfl
  rwa [← he]

private theorem signedSizeStoppedBracket_expectation {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) (t : Time)
    (hQ : Continuous (fun g : E => (signedSizeCovarianceCoefficient g).re)) :
    (∫ ω in signedInitialSizeCutoff X K,
      (signedSizeResidualPath a b (X ω) (min t (signedSizeExit X n ω)))^2 ∂(P : Measure Ω)) ≤
    16 * timeIntegral (signedSizeStoppedSecondMoment (P : Measure Ω) (signedInitialSizeCutoff X K) X n) t := by
  let A := signedInitialSizeCutoff X K
  let ν := (P : Measure Ω).restrict A
  let σ := signedSizeExit X n
  let N (s : Time) (ω : Ω) := signedSizeResidualPath a b (X ω) (min s (σ ω))
  let V (s : Time) (ω : Ω) :=
    timeIntegral (fun q => (signedSizeCovarianceCoefficient (X ω q)).re) (min s (σ ω))
  let C := 2 * (n : ℝ) + signedSizeGrowthConstant a b * (1 + (n : ℝ)) * n
  have hn (s : Time) : StronglyMeasurable (N s) :=
    ((h.stoppedResidual_martingale n).stronglyAdapted s).mono (F.le s)
  have hv (s : Time) : StronglyMeasurable (V s) :=
    ((continuous_path_timeIntegral hQ).measurable.comp
      (h.measurable.prodMk (measurable_const.min (measurable_signedSizeExit_of_characteristics h n)))).stronglyMeasurable
  have hni : Integrable (fun ω => N t ω ^ 2) ν := by
    apply Integrable.of_bound ((hn t).measurable.pow_const 2).aestronglyMeasurable (C ^ 2)
    refine Eventually.of_forall fun ω => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_signedSizeResidual_before_le a b X n ω (min_le_right _ _)) 2
  have hvi : Integrable (V t) ν :=
    Integrable.of_bound (hv t).aestronglyMeasurable (16 * (n : ℝ) ^ 2 * n)
      (Eventually.of_forall fun ω => norm_signedSizeBracketIntegral_before_le X n ω (min_le_right _ _))
  have hz (ω : Ω) : N 0 ω ^ 2 - V 0 ω = 0 := by
    change signedSizeResidual a b X (min 0 (σ ω)) ω ^ 2 -
      timeIntegral (fun q => (signedSizeCovarianceCoefficient (X ω q)).re) (min 0 (σ ω)) = 0
    simp [signedSizeResidual, timeIntegral]
  have he := initial_event_square_eq_compensator N V (signedSizeStoppedSquare_martingale h n hQ)
    hz (signedInitialSizeCutoff_measurable (h.adapted 0) K) t hni hvi
  have hswap := signedSizeStoppedMoment_integral_swap h K n t
  change (∫ ω, N t ω ^ 2 ∂ν) ≤ _
  rw [he]
  calc
    _ ≤ ∫ ω in A, 16 * timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t ∂(P : Measure Ω) :=
      integral_mono hvi (hswap.1.const_mul 16) (fun ω => signedSizeStoppedBracket_path_energy X n ω t hQ)
    _ = _ := by rw [integral_const_mul, hswap.2]

private theorem signedSizeStoppedDrift_expectation {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) {t T : Time} (ht : t ≤ T) :
    (∫ ω in signedInitialSizeCutoff X K,
      (prefixNorm t (stoppedRealPath (signedSizeDriftIntegralPath a b (X ω))
        (signedSizeExit X n ω)))^2 ∂(P : Measure Ω)) ≤
      (T : ℝ) * (signedSizeGrowthConstant a b)^2 *
        timeIntegral (signedSizeStoppedSecondMoment (P : Measure Ω)
          (signedInitialSizeCutoff X K) X n) t := by
  let C := signedSizeGrowthConstant a b
  have hswap := signedSizeStoppedMoment_integral_swap h K n t
  have ht' : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have hnon (ω : Ω) : 0 ≤ timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t :=
    intervalIntegral.integral_nonneg t.coe_nonneg (fun r _ => sq_nonneg _)
  have hcmp (ω : Ω) :=
    (signedSizeStoppedDrift_path_energy a b X n ω t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (sq_nonneg C)) (hnon ω))
  calc
    _ ≤ ∫ ω in signedInitialSizeCutoff X K,
      (T : ℝ) * C ^ 2 * timeIntegral (fun q => signedSizeStoppedSupSquare X n q ω) t ∂(P : Measure Ω) :=
      integral_mono (signedSizeStoppedDrift_integrable h K n t) (hswap.1.const_mul _) hcmp
    _ = _ := by rw [integral_const_mul, hswap.2]

private theorem signedStoppedEnergy_of_covarianceContinuity {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) (T : Time)
    (hQ : Continuous (fun g : E => (signedSizeCovarianceCoefficient g).re)) :
    SignedStoppedEnergyData P F a b X (signedInitialSizeCutoff X K) n T := by
  refine ⟨h, signedInitialSizeCutoff_measurable (h.adapted 0) K,
    signedInitialSizeCutoff_initialSquare_integrable (P : Measure Ω) (h.adapted 0) K,
    signedSizeStoppedMoment_integrable h K n, continuous_signedSizeStoppedMoment h K n,
    h.stoppedResidual_martingale n, ?_, fun t _ => signedSizeStoppedDrift_integrable h K n t,
    fun t _ => signedSizeStoppedBracket_expectation h K n t hQ,
    fun _ ht => signedSizeStoppedDrift_expectation h K n ht⟩
  let C := signedSizeGrowthConstant a b
  have hC := signedSizeGrowthConstant_nonneg a b
  refine ⟨2 * (n : ℝ) + C * (1 + (n : ℝ)) * n, by positivity, fun ω t _ => ?_⟩
  exact norm_signedSizeResidual_before_le a b X n ω (min_le_right t (signedSizeExit X n ω))

/-- The original signed size characteristics supply every stopped energy field
for the initial-size cutoff. The Doob, Grönwall and Fatou implications can
therefore be applied on the same filtration. -/
theorem SignedSizeCharacteristics.toStoppedEnergyData {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    (h : SignedSizeCharacteristics P F a b X) (K n : ℕ) (T : Time) :
    SignedStoppedEnergyData P F a b X (signedInitialSizeCutoff X K) n T :=
  signedStoppedEnergy_of_covarianceContinuity h K n T continuous_signedSizeCovarianceCoefficient_re

end LaguerrePolyaEvolutions
