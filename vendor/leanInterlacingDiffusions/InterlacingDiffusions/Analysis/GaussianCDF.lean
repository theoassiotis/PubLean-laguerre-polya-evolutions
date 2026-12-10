module

public import InterlacingDiffusions.Analysis.GaussianConvolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! Actual scalar cumulative and tail integrals used in the Brownian
specialization of the interlacing projection/intertwining identities. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InterlacingDiffusions

def gaussianCDF (v : ℝ≥0) (x z : ℝ) : ℝ :=
  ∫ u in Iic z, gaussianPDFReal x v u

theorem gaussianPDFReal_comm (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal x v y = gaussianPDFReal y v x := by
  unfold gaussianPDFReal
  congr 2
  ring

theorem integral_gaussianPDFReal_Ici (v : ℝ≥0) (x z : ℝ) :
    (∫ y in Ici x, gaussianPDFReal z v y) = gaussianCDF v x z := by
  have he : MeasurableEmbedding (fun u : ℝ => x + z - u) :=
    (Homeomorph.subLeft (x + z)).isClosedEmbedding.measurableEmbedding
  have h := he.setIntegral_map (μ := volume) (gaussianPDFReal z v) (Ici x)
  rw [(volume.measurePreserving_sub_left (x + z)).map_eq] at h
  have hpre : (fun u : ℝ => x + z - u) ⁻¹' Ici x = Iic z := by
    ext u
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro hu <;> linarith
  rw [hpre] at h
  rw [h]
  unfold gaussianCDF
  apply setIntegral_congr_fun measurableSet_Iic
  intro u hu
  have hs : (x + z - u - z) ^ 2 = (u - x) ^ 2 := by ring
  simp only [gaussianPDFReal, hs]

theorem integral_gaussianPDFReal_Iic (v : ℝ≥0) (x z : ℝ) :
    (∫ y in Iic z, gaussianPDFReal x v y) = gaussianCDF v x z := rfl

theorem gaussianCDF_nonneg (v : ℝ≥0) (x z : ℝ) : 0 ≤ gaussianCDF v x z :=
  integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)

theorem gaussianCDF_le_one {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    gaussianCDF v x z ≤ 1 := by
  rw [← integral_gaussianPDFReal_eq_one x hv]
  exact setIntegral_le_integral (integrable_gaussianPDFReal _ _)
    (Filter.Eventually.of_forall (fun _ => gaussianPDFReal_nonneg _ _ _))

theorem integral_gaussianPDFReal_Icc {v : ℝ≥0} (x : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Icc a b, gaussianPDFReal y v x) = gaussianCDF v a x - gaussianCDF v b x := by
  simp_rw [← integral_gaussianPDFReal_Ici v]
  rw [intervalIntegral.integral_Ici_sub_Ici (integrable_gaussianPDFReal x v).integrableOn hab]
  rw [integral_Icc_eq_integral_Ico]
  apply setIntegral_congr_fun measurableSet_Ico
  intro y hy
  exact gaussianPDFReal_comm v y x

theorem integral_gaussianPDFReal_right_tail {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    (∫ y in Ici z, gaussianPDFReal x v y) = 1 - gaussianCDF v x z := by
  have h := intervalIntegral.integral_Iic_add_Ioi
    (b := z) (μ := volume) (f := gaussianPDFReal x v)
    (integrable_gaussianPDFReal x v).integrableOn
    (integrable_gaussianPDFReal x v).integrableOn
  rw [integral_gaussianPDFReal_eq_one x hv] at h
  rw [integral_Ici_eq_integral_Ioi]
  unfold gaussianCDF
  linarith

theorem integral_gaussianPDFReal_Icc_fixed {v : ℝ≥0} (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Icc a b, gaussianPDFReal x v y) = gaussianCDF v x b - gaussianCDF v x a := by
  unfold gaussianCDF
  rw [intervalIntegral.integral_Iic_sub_Iic
    (integrable_gaussianPDFReal x v).integrableOn
    (integrable_gaussianPDFReal x v).integrableOn,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- The actual Brownian Siegmund-duality probability identity, including time
zero. With this source-compatible scale/speed convention Brownian motion is
its own Siegmund dual. No general endpoint classification is inferred. -/
theorem gaussian_siegmund_duality (v : ℝ≥0) (x y : ℝ) :
    gaussianReal x v (Iic y) = gaussianReal y v (Ici x) := by
  by_cases hv : v = 0
  · subst v
    by_cases hxy : x ≤ y <;> simp [gaussianReal_zero_var, hxy]
  · rw [gaussianReal_apply_eq_integral x hv,
      gaussianReal_apply_eq_integral y hv,
      integral_gaussianPDFReal_Ici]
    rfl

end InterlacingDiffusions
