import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Deterministic interval identities for the finite-variation factors in
a stopped characteristic-function argument. -/

open MeasureTheory Set
open scoped NNReal

namespace ISDE.Finite

/-- Restricting both endpoints at the same deterministic cap amounts to
restricting the integrand to the times at or below that cap. -/
theorem setIntegral_Ioc_min_eq_indicator
    (s t ρ : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℂ) :
    (∫ r in Ioc ((min s ρ : ℝ≥0) : ℝ) ((min t ρ : ℝ≥0) : ℝ), f r) =
      ∫ r in Ioc (s : ℝ) (t : ℝ), if r ≤ (ρ : ℝ) then f r else 0 := by
  rw [show (fun r : ℝ => if r ≤ (ρ : ℝ) then f r else 0) = (Iic (ρ : ℝ)).indicator f by rfl,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Ioc_inter_Iic, NNReal.coe_min, NNReal.coe_min]
  by_cases hs : s ≤ ρ
  · rw [min_eq_left (show (s : ℝ) ≤ (ρ : ℝ) from hs)]
  · have hρs : ρ ≤ s := le_of_lt (lt_of_not_ge hs)
    rw [min_eq_right (show (ρ : ℝ) ≤ (s : ℝ) from hρs),
      min_eq_right (show (ρ : ℝ) ≤ (t : ℝ) from hρs.trans hst)]
    simp [Ioc_eq_empty (not_lt_of_ge (show (ρ : ℝ) ≤ (s : ℝ) from hρs))]

/-- The ordinary time primitive of the compensating drift of the complex
logarithmic test. -/
noncomputable def complexPhasePrimitive (b U : ℝ≥0 → ℂ) (t : ℝ≥0) : ℂ :=
  ∫ r in Ioc (0:ℝ) (t:ℝ), -(b r.toNNReal * U r.toNNReal)

/-- Difference formulas for the integrating factor and its product with
the compensating primitive. The derivative is needed only at positive times. -/
theorem complexPhasePrimitive_increments (b U V : ℝ≥0 → ℂ)
    (hb : Continuous b) (hU : Continuous U) (hV : Continuous V)
    (hVder : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun u : ℝ => V u.toNNReal) (b r.toNNReal * V r.toNNReal) r)
    (s t : ℝ≥0) (hst : s ≤ t) :
    V t - V s = (∫ r in Ioc (s:ℝ) (t:ℝ), b r.toNNReal * V r.toNNReal) ∧
      V t * complexPhasePrimitive b U t - V s * complexPhasePrimitive b U s =
        ∫ r in Ioc (s:ℝ) (t:ℝ), b r.toNNReal * V r.toNNReal *
          (complexPhasePrimitive b U r.toNNReal - U r.toNNReal) := by
  let B (r : ℝ) := b r.toNNReal
  let A (r : ℝ) := U r.toNNReal
  let W (r : ℝ) := V r.toNNReal
  let J (r : ℝ) := -(B r * A r)
  let C (r : ℝ) := ∫ u in (0:ℝ)..r, J u
  have hB' : Continuous B := hb.comp continuous_real_toNNReal
  have hA' : Continuous A := hU.comp continuous_real_toNNReal
  have hW' : Continuous W := hV.comp continuous_real_toNNReal
  have hJ : Continuous J := (hB'.mul hA').neg
  have hCd (r : ℝ) : HasDerivAt C (J r) r :=
    intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable _ _)
      hJ.stronglyMeasurable.stronglyMeasurableAtFilter hJ.continuousAt
  have hC : Continuous C := continuous_iff_continuousAt.mpr fun r => (hCd r).continuousAt
  have hEq (r : ℝ) (hr : 0 ≤ r) :
      C r = complexPhasePrimitive b U r.toNNReal := by
    rw [show C r = ∫ u in (0:ℝ)..r, J u by rfl, intervalIntegral.integral_of_le hr,
      complexPhasePrimitive, Real.coe_toNNReal _ hr]
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have hFirst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst'
    hW'.continuousOn
    (fun r (hr : r ∈ Ioo (s : ℝ) (t : ℝ)) => hVder r (s.coe_nonneg.trans_lt hr.1))
    ((hB'.mul hW').intervalIntegrable _ _)
  have hProduct (r : ℝ) (hr : r ∈ Ioo (s : ℝ) (t : ℝ)) :
      HasDerivAt (fun u => W u * C u) (B r * W r * (C r - A r)) r := by
    have h := (hVder r (s.coe_nonneg.trans_lt hr.1)).mul (hCd r)
    convert h using 1
    dsimp only [B, A, W, J]
    ring
  have hSecond := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst'
    (hW'.mul hC).continuousOn hProduct
    (((hB'.mul hW').mul (hC.sub hA')).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hst'] at hFirst hSecond
  have hSecondInt :
      (∫ r in Ioc (s : ℝ) (t : ℝ), B r * W r * (C r - A r)) =
        ∫ r in Ioc (s:ℝ) (t:ℝ), b r.toNNReal * V r.toNNReal *
          (complexPhasePrimitive b U r.toNNReal - U r.toNNReal) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    change B r * W r * (C r - A r) = _
    rw [hEq r (s.coe_nonneg.trans hr.1.le)]
  rw [hSecondInt] at hSecond
  refine ⟨?_, ?_⟩
  · simpa only [W, Real.toNNReal_coe] using hFirst.symm
  · simp only [Pi.mul_apply] at hSecond
    rw [show C (s : ℝ) = complexPhasePrimitive b U s by simpa using hEq (s : ℝ) s.coe_nonneg,
      show C (t : ℝ) = complexPhasePrimitive b U t by simpa using hEq (t : ℝ) t.coe_nonneg] at hSecond
    simpa only [W, Real.toNNReal_coe] using hSecond.symm

end ISDE.Finite
