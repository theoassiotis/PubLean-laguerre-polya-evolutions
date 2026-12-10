module

public import LaguerrePilot.Internal.AffineDensity
import Mathlib.Tactic

public section

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set

namespace LaguerrePilot.Internal

/-- The Beta normalizer in the exact Gamma convention of equation (6). -/
lemma inv_beta_symmetric (θ : ℝ) :
    1 / beta θ θ = Real.Gamma (2 * θ) / Real.Gamma θ ^ (2 : ℕ) := by
  simp only [beta, one_div_div, pow_two, two_mul]

/-- The gap exponent after including the reciprocal Jacobian. -/
lemma gap_rpow_factor (g θ : ℝ) (hg : 0 < g) :
    g ^ (1 - 2 * θ) = g⁻¹ / (g ^ (θ - 1) * g ^ (θ - 1)) := by
  calc
    g ^ (1 - 2 * θ) = g ^ ((-1 : ℝ) - ((θ - 1) + (θ - 1))) := by congr 1; ring
    _ = g ^ (-1 : ℝ) / (g ^ (θ - 1) * g ^ (θ - 1)) := by
      rw [Real.rpow_sub hg, Real.rpow_add hg]
    _ = _ := by rw [Real.rpow_neg_one]

/-- In the interior, affine Beta density is precisely the n=1 Dixon–Anderson formula. -/
lemma affineBeta_density_interior (θ x1 x2 y : ℝ) (hy : y ∈ Ioo x1 x2) :
    (x2 - x1)⁻¹ * betaPDFReal θ θ ((y - x1) / (x2 - x1)) =
      dixonAnderson21DensityExpr θ x1 x2 y := by
  have hg : 0 < x2 - x1 := sub_pos.mpr (hy.1.trans hy.2)
  have ha : 0 < y - x1 := sub_pos.mpr hy.1
  have hb : 0 < x2 - y := sub_pos.mpr hy.2
  have hu : 0 < (y - x1) / (x2 - x1) ∧ (y - x1) / (x2 - x1) < 1 := by
    constructor
    · exact div_pos ha hg
    · apply (div_lt_one hg).2
      linarith only [hy.2]
  have hsub : 1 - (y - x1) / (x2 - x1) = (x2 - y) / (x2 - x1) := by
    field_simp
    ring
  rw [betaPDFReal, ite_eq_left hu, hsub, inv_beta_symmetric,
    Real.div_rpow ha.le hg.le, Real.div_rpow hb.le hg.le,
    dixonAnderson21DensityExpr,
    abs_of_pos ha, abs_of_neg (sub_neg.mpr hy.2), neg_sub,
    gap_rpow_factor _ _ hg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Full transported density, with its support recorded by an indicator. -/
lemma affineBeta_density_indicator (θ x1 x2 y : ℝ) (h : x1 < x2) :
    ENNReal.ofReal (x2 - x1)⁻¹ * betaPDF θ θ ((y - x1) / (x2 - x1)) =
      (Ioo x1 x2).indicator
        (fun z => ENNReal.ofReal (dixonAnderson21DensityExpr θ x1 x2 z)) y := by
  have hg : 0 < x2 - x1 := sub_pos.mpr h
  by_cases hy : y ∈ Ioo x1 x2
  · rw [indicator_of_mem hy, betaPDF, ← ENNReal.ofReal_mul (inv_nonneg.mpr hg.le),
      affineBeta_density_interior θ x1 x2 y hy]
  · have hu : ¬ (0 < (y - x1) / (x2 - x1) ∧ (y - x1) / (x2 - x1) < 1) := by
      intro hu
      apply hy
      constructor
      · have := (div_pos_iff_of_pos_right hg).mp hu.1
        linarith only [this]
      · have := (div_lt_one hg).mp hu.2
        linarith only [this]
    rw [indicator_of_notMem hy, betaPDF, betaPDFReal, ite_eq_right hu,
      ENNReal.ofReal_zero, mul_zero]

set_option linter.unusedVariables false in
/-- The source density identification, under the stated hypotheses. -/
theorem affineBetaMeasure_eq_dixonAnderson21
    (β θ x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (hx1 : 0 ≤ x1) (hx12 : x1 < x2)
    : affineBetaMeasure θ x1 x2 =
      (volume.restrict (Set.Ioo x1 x2)).withDensity
        (fun y => ENNReal.ofReal
          (dixonAnderson21DensityExpr θ x1 x2 y)) := by
  rw [affineBetaMeasure_density θ x1 x2 hx12]
  simp_rw [affineBeta_density_indicator θ x1 x2 _ hx12]
  exact withDensity_indicator measurableSet_Ioo _

end LaguerrePilot.Internal
