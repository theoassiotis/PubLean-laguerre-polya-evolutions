module

public import InterlacingDiffusions.Analysis.GaussianCDFDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Positive real-time backward heat equations for actual scalar Gaussian
entries. The total wrappers use `Real.toNNReal`; every heat assertion requires
strictly positive time. No statement at zero or negative time is inferred. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology ContDiff

namespace InterlacingDiffusions

/-- Actual Gaussian density with real elapsed-time parameter. -/
def gaussianHeatPDF (t x z : ℝ) : ℝ := gaussianPDFReal x t.toNNReal z

/-- Actual Gaussian cumulative integral with real elapsed-time parameter. -/
def gaussianHeatCDF (t x z : ℝ) : ℝ := gaussianCDF t.toNNReal x z

/-- Actual signed source-derivative entry with real elapsed-time parameter. -/
def gaussianHeatC (t x z : ℝ) : ℝ := gaussianC t.toNNReal x z

/-- Exact density change of scale at positive time. -/
theorem gaussianHeatPDF_standardize {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    gaussianPDFReal 0 1 ((z - x) / Real.sqrt t) =
      Real.sqrt t * gaussianHeatPDF t x z := by
  have hc : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hv : (NNReal.mk (Real.sqrt t ^ 2) (sq_nonneg _) : ℝ≥0) = t.toNNReal := by
    apply NNReal.coe_injective
    change Real.sqrt t ^ 2 = max t 0
    rw [Real.sq_sqrt ht.le, max_eq_left ht.le]
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hc (z - x)
  rw [mul_zero, mul_one, hv, abs_of_pos (Real.sqrt_pos.mpr ht)] at h
  have hshift := gaussianPDFReal_sub (μ := 0) (v := t.toNNReal) z x
  simpa only [div_eq_inv_mul, zero_add, hshift, gaussianHeatPDF] using h

/-- The actual cumulative integral changes to the standard Gaussian cumulative
integral, by the Gaussian measure's genuine affine change of scale. -/
theorem gaussianHeatCDF_standardize {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    gaussianHeatCDF t x z = gaussianCDF 1 0 ((z - x) / Real.sqrt t) := by
  have hc : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hv : (NNReal.mk (Real.sqrt t ^ 2) (sq_nonneg _) : ℝ≥0) = t.toNNReal := by
    apply NNReal.coe_injective
    change Real.sqrt t ^ 2 = max t 0
    rw [Real.sq_sqrt ht.le, max_eq_left ht.le]
  have hmap : (gaussianReal 0 1).map (fun r : ℝ => Real.sqrt t * r + x) =
      gaussianReal x t.toNNReal := by
    change Measure.map ((fun r : ℝ => r + x) ∘ (fun r : ℝ => Real.sqrt t * r))
      (gaussianReal 0 1) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one, hv, gaussianReal_map_add_const, zero_add]
  have hpre : (fun r : ℝ => Real.sqrt t * r + x) ⁻¹' Iic z =
      Iic ((z - x) / Real.sqrt t) := by
    ext r
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hc]
    constructor <;> intro h <;> nlinarith
  have hm := congrArg (fun μ : Measure ℝ => μ (Iic z)) hmap
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre,
    gaussianReal_apply_eq_integral 0 (show (1 : ℝ≥0) ≠ 0 by norm_num),
    gaussianReal_apply_eq_integral x (ne_of_gt (Real.toNNReal_pos.mpr ht))] at hm
  apply (ENNReal.ofReal_eq_ofReal_iff (gaussianCDF_nonneg _ _ _) (gaussianCDF_nonneg _ _ _)).mp
  exact hm.symm

/-- Differentiation in the source coordinate of the actual density. -/
theorem hasDerivAt_gaussianHeatPDF_mean {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun y => gaussianHeatPDF t y z)
      ((z - x) / t * gaussianHeatPDF t x z) x := by
  have h := hasDerivAt_gaussianPDFReal_mean (ne_of_gt (Real.toNNReal_pos.mpr ht)) x z
  simpa [gaussianHeatPDF, Real.toNNReal_of_nonneg ht.le] using h

/-- Positive-time derivative of the actual Gaussian density. -/
theorem hasDerivAt_gaussianHeatPDF_time {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun s => gaussianHeatPDF s x z)
      (((z - x)^2 / (2 * t^2) - 1 / (2 * t)) * gaussianHeatPDF t x z) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs0 := ne_of_gt hs
  have ht0 := ne_of_gt ht
  have hroot := Real.hasDerivAt_sqrt ht0
  have hinv := hroot.inv hs0
  have harg := (hasDerivAt_const t (z - x)).div hroot hs0
  have hstd := (hasDerivAt_gaussianPDFReal (show (1 : ℝ≥0) ≠ 0 by norm_num)
    0 ((z - x) / Real.sqrt t)).comp t harg
  have h := hinv.mul hstd
  have hvalue := gaussianHeatPDF_standardize ht x z
  have hsq := Real.sq_sqrt ht.le
  have h' : HasDerivAt (fun s => (Real.sqrt s)⁻¹ *
      gaussianPDFReal 0 1 ((z - x) / Real.sqrt s))
      (((z - x)^2 / (2 * t^2) - 1 / (2 * t)) * gaussianHeatPDF t x z) t := by
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, Pi.inv_apply, Pi.div_apply]
      rw [hvalue]
      norm_num
      field_simp [hs0, ht0]
      ring_nf
      have hsq4 : Real.sqrt t ^ 4 = t ^ 2 := by
        calc
          _ = (Real.sqrt t ^ 2) ^ 2 := by ring
          _ = t ^ 2 := by rw [hsq]
      rw [hsq4, hsq]
      ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [gaussianHeatPDF_standardize hs x z]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hs)]

/-- Actual second source derivative of the density. -/
theorem hasDerivAt_gaussianHeatPDF_mean_deriv {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun y => deriv (fun r => gaussianHeatPDF t r z) y)
      (((z - x)^2 / t^2 - 1 / t) * gaussianHeatPDF t x z) x := by
  have hlin := ((hasDerivAt_const x z).sub (hasDerivAt_id x)).div_const t
  have h := hlin.mul (hasDerivAt_gaussianHeatPDF_mean ht x z)
  have h' : HasDerivAt (fun y => (z - y) / t * gaussianHeatPDF t y z)
      (((z - x)^2 / t^2 - 1 / t) * gaussianHeatPDF t x z) x := by
    convert h using 1
    · rfl
    · dsimp
      field_simp
      ring
  apply h'.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => (hasDerivAt_gaussianHeatPDF_mean ht y z).deriv)

/-- The genuine backward heat equation in the source coordinate at positive time. -/
theorem gaussianHeatPDF_heat {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    deriv (fun s => gaussianHeatPDF s x z) t =
      (1 / 2 : ℝ) * deriv (fun y => deriv (fun r => gaussianHeatPDF t r z) y) x := by
  rw [(hasDerivAt_gaussianHeatPDF_time ht x z).deriv,
    (hasDerivAt_gaussianHeatPDF_mean_deriv ht x z).deriv]
  field_simp

/-- Positive-time derivative of the actual Gaussian cumulative integral. -/
theorem hasDerivAt_gaussianHeatCDF_time {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun s => gaussianHeatCDF s x z)
      (-(z - x) / (2 * t) * gaussianHeatPDF t x z) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs0 := ne_of_gt hs
  have ht0 := ne_of_gt ht
  have hroot := Real.hasDerivAt_sqrt ht0
  have harg := (hasDerivAt_const t (z - x)).div hroot hs0
  have h := (hasDerivAt_gaussianCDF_right (show (1 : ℝ≥0) ≠ 0 by norm_num)
    0 ((z - x) / Real.sqrt t)).comp t harg
  have h' : HasDerivAt (fun s => gaussianCDF 1 0 ((z - x) / Real.sqrt s))
      (-(z - x) / (2 * t) * gaussianHeatPDF t x z) t := by
    convert h using 1
    · rfl
    · rw [gaussianHeatPDF_standardize ht x z]
      field_simp [hs0, ht0]
      rw [Real.sq_sqrt ht.le]
      ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact gaussianHeatCDF_standardize hs x z

/-- Source derivative of the actual cumulative integral. -/
theorem hasDerivAt_gaussianHeatCDF_mean {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun y => gaussianHeatCDF t y z) (-gaussianHeatPDF t x z) x :=
  hasDerivAt_gaussianCDF_mean (ne_of_gt (Real.toNNReal_pos.mpr ht)) x z

/-- Actual second source derivative of the cumulative integral. -/
theorem hasDerivAt_gaussianHeatCDF_mean_deriv {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun y => deriv (fun r => gaussianHeatCDF t r z) y)
      (-(z - x) / t * gaussianHeatPDF t x z) x := by
  have h := (hasDerivAt_gaussianHeatPDF_mean ht x z).neg
  have h' : HasDerivAt (fun y => -gaussianHeatPDF t y z)
      (-(z - x) / t * gaussianHeatPDF t x z) x := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => (hasDerivAt_gaussianHeatCDF_mean ht y z).deriv)

/-- The actual cumulative integral satisfies the backward heat equation. -/
theorem gaussianHeatCDF_heat {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    deriv (fun s => gaussianHeatCDF s x z) t =
      (1 / 2 : ℝ) * deriv (fun y => deriv (fun r => gaussianHeatCDF t r z) y) x := by
  rw [(hasDerivAt_gaussianHeatCDF_time ht x z).deriv,
    (hasDerivAt_gaussianHeatCDF_mean_deriv ht x z).deriv]
  ring

/-- The real-time signed entry is the actual negative source derivative. -/
theorem gaussianHeatC_eq {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    gaussianHeatC t x z = -((z - x) / t) * gaussianHeatPDF t x z := by
  rw [gaussianHeatC, gaussianC_eq (ne_of_gt (Real.toNNReal_pos.mpr ht))]
  simp [gaussianHeatPDF, Real.toNNReal_of_nonneg ht.le]

/-- Positive-time derivative of the actual signed derivative entry. -/
theorem hasDerivAt_gaussianHeatC_time {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun s => gaussianHeatC s x z)
      ((3 * (z - x) / (2 * t^2) - (z - x)^3 / (2 * t^3)) * gaussianHeatPDF t x z) t := by
  have hlin := (hasDerivAt_const t (-(z - x))).div (hasDerivAt_id t) (ne_of_gt ht)
  have h := hlin.mul (hasDerivAt_gaussianHeatPDF_time ht x z)
  have h' : HasDerivAt (fun s => -(z - x) / s * gaussianHeatPDF s x z)
      ((3 * (z - x) / (2 * t^2) - (z - x)^3 / (2 * t^3)) * gaussianHeatPDF t x z) t := by
    convert h using 1
    · rfl
    · dsimp
      field_simp
      ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [gaussianHeatC_eq hs x z]
  ring

/-- Source derivative of the actual signed derivative entry. -/
theorem hasDerivAt_gaussianHeatC_mean {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun y => gaussianHeatC t y z)
      ((1 / t - (z - x)^2 / t^2) * gaussianHeatPDF t x z) x := by
  have hlin := (((hasDerivAt_const x z).sub (hasDerivAt_id x)).div_const t).neg
  have h := hlin.mul (hasDerivAt_gaussianHeatPDF_mean ht x z)
  have h' : HasDerivAt (fun y => -((z - y) / t) * gaussianHeatPDF t y z)
      ((1 / t - (z - x)^2 / t^2) * gaussianHeatPDF t x z) x := by
    convert h using 1
    · rfl
    · dsimp
      field_simp
      ring
  apply h'.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => gaussianHeatC_eq ht y z)

/-- Actual second source derivative of the signed derivative entry. -/
theorem hasDerivAt_gaussianHeatC_mean_deriv {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun y => deriv (fun r => gaussianHeatC t r z) y)
      ((3 * (z - x) / t^2 - (z - x)^3 / t^3) * gaussianHeatPDF t x z) x := by
  have hcoef := (hasDerivAt_const x (1 / t)).sub
    ((((hasDerivAt_const x z).sub (hasDerivAt_id x)).pow 2).div_const (t^2))
  have h := hcoef.mul (hasDerivAt_gaussianHeatPDF_mean ht x z)
  have h' : HasDerivAt (fun y => (1 / t - (z - y)^2 / t^2) * gaussianHeatPDF t y z)
      ((3 * (z - x) / t^2 - (z - x)^3 / t^3) * gaussianHeatPDF t x z) x := by
    convert h using 1
    · rfl
    · dsimp
      field_simp
      ring
  apply h'.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => (hasDerivAt_gaussianHeatC_mean ht y z).deriv)

/-- The actual signed derivative entry satisfies the backward heat equation,
proved by explicit derivatives rather than an assumed commutation rule. -/
theorem gaussianHeatC_heat {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    deriv (fun s => gaussianHeatC s x z) t =
      (1 / 2 : ℝ) * deriv (fun y => deriv (fun r => gaussianHeatC t r z) y) x := by
  rw [(hasDerivAt_gaussianHeatC_time ht x z).deriv,
    (hasDerivAt_gaussianHeatC_mean_deriv ht x z).deriv]
  field_simp

/-- The open joint time/source/target domain on which the heat entries are smooth. -/
def positiveGaussianTimeDomain : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1}

/-- Joint smoothness of the actual density on the positive-time domain. -/
theorem contDiffOn_gaussianHeatPDF :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => gaussianHeatPDF q.1 q.2.1 q.2.2)
      positiveGaussianTimeDomain := by
  have ht : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) positiveGaussianTimeDomain := contDiffOn_fst
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) positiveGaussianTimeDomain := contDiffOn_snd.fst
  have hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) positiveGaussianTimeDomain := contDiffOn_snd.snd
  have hden : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => 2 * Real.pi * q.1)
      positiveGaussianTimeDomain := contDiffOn_const.mul ht
  have hden0 : ∀ q ∈ positiveGaussianTimeDomain, 2 * Real.pi * q.1 ≠ 0 := by
    intro q hq
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hq)
  have hroot := hden.sqrt hden0
  have hroot0 : ∀ q ∈ positiveGaussianTimeDomain, Real.sqrt (2 * Real.pi * q.1) ≠ 0 := by
    intro q hq
    exact Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hq)
  have hnorm := hroot.inv hroot0
  have htime2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => 2 * q.1)
      positiveGaussianTimeDomain := contDiffOn_const.mul ht
  have hexp := (((hz.sub hx).pow 2).neg.div htime2
    (fun q hq => mul_ne_zero (by norm_num) (ne_of_gt hq))).exp
  apply (hnorm.mul hexp).congr
  intro q hq
  simp only [gaussianHeatPDF, gaussianPDFReal, Pi.inv_apply, Pi.div_apply]
  rw [Real.coe_toNNReal q.1 hq.le]

private theorem contDiff_gaussianCDF_standard : ContDiff ℝ ∞ (gaussianCDF 1 0) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun z => (hasDerivAt_gaussianCDF_right (show (1 : ℝ≥0) ≠ 0 by norm_num) 0 z).differentiableAt, ?_⟩
  have he : deriv (gaussianCDF 1 0) = gaussianPDFReal 0 1 := by
    ext z
    exact deriv_gaussianCDF_right (show (1 : ℝ≥0) ≠ 0 by norm_num) 0 z
  rw [he]
  unfold gaussianPDFReal
  fun_prop

/-- Joint smoothness of the actual cumulative integral, derived from its actual
standardized integral and genuine endpoint derivative. -/
theorem contDiffOn_gaussianHeatCDF :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => gaussianHeatCDF q.1 q.2.1 q.2.2)
      positiveGaussianTimeDomain := by
  have ht : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) positiveGaussianTimeDomain := contDiffOn_fst
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) positiveGaussianTimeDomain := contDiffOn_snd.fst
  have hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) positiveGaussianTimeDomain := contDiffOn_snd.snd
  have hroot := ht.sqrt (fun q hq => ne_of_gt hq)
  have harg := (hz.sub hx).div hroot
    (fun q hq => ne_of_gt (Real.sqrt_pos.mpr hq))
  apply (contDiff_gaussianCDF_standard.comp_contDiffOn harg).congr
  intro q hq
  exact gaussianHeatCDF_standardize hq q.2.1 q.2.2

/-- Joint smoothness of the actual signed derivative entry. -/
theorem contDiffOn_gaussianHeatC :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => gaussianHeatC q.1 q.2.1 q.2.2)
      positiveGaussianTimeDomain := by
  have ht : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) positiveGaussianTimeDomain := contDiffOn_fst
  have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) positiveGaussianTimeDomain := contDiffOn_snd.fst
  have hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) positiveGaussianTimeDomain := contDiffOn_snd.snd
  have hcoef := ((hz.sub hx).div ht (fun q hq => ne_of_gt hq)).neg
  apply (hcoef.mul contDiffOn_gaussianHeatPDF).congr
  intro q hq
  exact gaussianHeatC_eq hq q.2.1 q.2.2

end InterlacingDiffusions
