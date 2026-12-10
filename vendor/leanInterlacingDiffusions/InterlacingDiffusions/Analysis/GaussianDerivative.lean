module

public import InterlacingDiffusions.Analysis.GaussianCDF
public import InterlacingDiffusions.Analysis.GaussianEntrance
import Mathlib.Tactic

/-! Actual signed Gaussian derivative entries in the Brownian block kernel.
The parameter `v` is the variance (the Brownian elapsed time). -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal

namespace InterlacingDiffusions

/-- The signed starting-point derivative occurring in the `C` block. -/
def gaussianC (v : ℝ≥0) (a u : ℝ) : ℝ :=
  -deriv (fun r : ℝ => gaussianPDFReal r v u) a

/-- Spatial differentiation of an actual Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (a u : ℝ) :
    HasDerivAt (gaussianPDFReal a v)
      (-((u - a) / (v : ℝ)) * gaussianPDFReal a v u) u := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h := (((((hasDerivAt_id u).sub_const a).pow 2).neg.div_const
    (2 * (v : ℝ))).exp).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  convert h using 1
  · rfl
  · dsimp [gaussianPDFReal]
    simp only [pow_one, mul_one]
    field_simp

/-- Starting-point differentiation has the opposite sign from spatial differentiation. -/
theorem hasDerivAt_gaussianPDFReal_mean {v : ℝ≥0} (hv : v ≠ 0) (a u : ℝ) :
    HasDerivAt (fun r : ℝ => gaussianPDFReal r v u)
      (((u - a) / (v : ℝ)) * gaussianPDFReal a v u) a := by
  have h := hasDerivAt_gaussianPDFReal hv u a
  have he : (fun r : ℝ => gaussianPDFReal r v u) = gaussianPDFReal u v := by
    funext r
    exact gaussianPDFReal_comm v r u
  rw [he]
  convert h using 1
  rw [gaussianPDFReal_comm v a u]
  ring

theorem gaussianC_eq {v : ℝ≥0} (hv : v ≠ 0) (a u : ℝ) :
    gaussianC v a u = -((u - a) / (v : ℝ)) * gaussianPDFReal a v u := by
  rw [gaussianC, (hasDerivAt_gaussianPDFReal_mean hv a u).deriv]
  ring

theorem hasDerivAt_gaussianPDFReal_gaussianC {v : ℝ≥0} (hv : v ≠ 0) (a u : ℝ) :
    HasDerivAt (gaussianPDFReal a v) (gaussianC v a u) u := by
  rw [gaussianC_eq hv]
  exact hasDerivAt_gaussianPDFReal hv a u

/-- Full Lebesgue integrability of the signed derivative entry. -/
theorem integrable_gaussianC {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    Integrable (gaussianC v a) volume := by
  convert integrable_polynomial_gaussianPDFReal
    (C (-(v : ℝ)⁻¹) * (X - C a)) a hv using 1
  funext u
  rw [gaussianC_eq hv]
  simp only [eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv]
  ring

/-- The signed derivative has zero full-line integral. -/
theorem integral_gaussianC {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (∫ u : ℝ, gaussianC v a u) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (hasDerivAt_gaussianPDFReal_gaussianC hv a)
    (integrable_gaussianC hv a) (integrable_gaussianPDFReal a v)

/-- Its left-tail integral recovers the density, with positive sign. -/
theorem integral_gaussianC_Iic {v : ℝ≥0} (hv : v ≠ 0) (a z : ℝ) :
    (∫ u in Iic z, gaussianC v a u) = gaussianPDFReal a v z := by
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := z)
    (fun u _ => hasDerivAt_gaussianPDFReal_gaussianC hv a u)
    (integrable_gaussianC hv a).integrableOn
    (integrable_gaussianPDFReal a v).integrableOn
  simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_gaussianPDFReal_gaussianC hv a u)
    (integrable_gaussianC hv a).integrableOn hbot

/-- Its right-tail integral recovers the negative density. -/
theorem integral_gaussianC_Ici {v : ℝ≥0} (hv : v ≠ 0) (a z : ℝ) :
    (∫ u in Ici z, gaussianC v a u) = -gaussianPDFReal a v z := by
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := z)
    (fun u _ => hasDerivAt_gaussianPDFReal_gaussianC hv a u)
    (integrable_gaussianC hv a).integrableOn
    (integrable_gaussianPDFReal a v).integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => hasDerivAt_gaussianPDFReal_gaussianC hv a u)
    (integrable_gaussianC hv a).integrableOn htop

/-- Finite-interval integral of the actual signed derivative entry. -/
theorem integral_gaussianC_Icc {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ)
    {l r : ℝ} (hlr : l ≤ r) :
    (∫ u in Icc l r, gaussianC v a u) =
      gaussianPDFReal a v r - gaussianPDFReal a v l := by
  rw [← integral_gaussianC_Iic hv a r, ← integral_gaussianC_Iic hv a l,
    intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianC hv a).integrableOn
      (integrable_gaussianC hv a).integrableOn,
    intervalIntegral.integral_of_le hlr, integral_Icc_eq_integral_Ioc]

end InterlacingDiffusions
