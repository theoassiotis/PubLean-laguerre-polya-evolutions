module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Exact Gaussian shift densities and integration against an independent past state. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.DriftTilt

/-- The likelihood factor for shifting one centred real Gaussian increment
by a bounded past-measurable drift times its variance. -/
def gaussianTilt (v : ℝ≥0) (b z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-b*z-b^2*(v : ℝ)/2))

private theorem gaussianPDFReal_mul_tilt {v : ℝ≥0} (hv : 0 < v) (b z : ℝ) :
    gaussianPDFReal 0 v z * Real.exp (-b*z-b^2*(v : ℝ)/2) =
      gaussianPDFReal 0 v (z+b*(v : ℝ)) := by
  simp only [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  have hv' : (v : ℝ) ≠ 0 := (show 0 < (v : ℝ) from hv).ne'
  field_simp
  ring

/-- Against the tilted Gaussian measure, the shifted increment has its
original centred Gaussian law. -/
theorem lintegral_gaussian_tilt_shift {v : ℝ≥0} (hv : 0 < v) (b : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, gaussianTilt v b z * f (z+b*(v : ℝ)) ∂gaussianReal 0 v) =
      ∫⁻ z, f z ∂gaussianReal 0 v := by
  have hMeas : Measurable (fun z => gaussianTilt v b z * f (z+b*(v : ℝ))) := by
    unfold gaussianTilt
    fun_prop
  rw [gaussianReal_of_var_ne_zero _ hv.ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hMeas,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  calc
    _ = ∫⁻ z : ℝ, gaussianPDF 0 v (z+b*(v : ℝ)) * f (z+b*(v : ℝ)) := by
      apply lintegral_congr
      intro z
      change gaussianPDF 0 v z * (gaussianTilt v b z * f (z+b*(v : ℝ))) = _
      rw [← mul_assoc]
      congr 1
      rw [gaussianPDF, gaussianTilt, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_mul_tilt hv b z]
      rfl
    _ = _ := lintegral_add_right_eq_self (fun z => gaussianPDF 0 v z * f z) (b*(v : ℝ))

/-- Conditional Gaussian shift written as Borel product Fubini. The first
coordinate can include all the past state, including accumulated weights. -/
theorem lintegral_gaussian_tilt_of_indepFun
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → A} {Z : Ω → ℝ}
    (hU : Measurable U) (hZ : Measurable Z) (hI : IndepFun U Z P)
    {v : ℝ≥0} (hv : 0 < v) (hG : Measure.map Z P = gaussianReal 0 v)
    {b : A → ℝ} (hb : Measurable b) {f : A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, gaussianTilt v (b (U ω)) (Z ω) *
      f (U ω,Z ω+b (U ω)*(v : ℝ)) ∂P) =
      ∫⁻ a, ∫⁻ z, f (a,z) ∂gaussianReal 0 v ∂Measure.map U P := by
  let G : A × ℝ → ℝ≥0∞ := fun q =>
    gaussianTilt v (b q.1) q.2 * f (q.1,q.2+b q.1*(v : ℝ))
  have hGm : Measurable G := by
    unfold G gaussianTilt
    fun_prop
  change (∫⁻ ω, G (U ω,Z ω) ∂P) = _
  rw [← lintegral_map hGm (hU.prodMk hZ),hI.map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable,
    hG,lintegral_prod _ hGm.aemeasurable]
  apply lintegral_congr
  intro a
  exact lintegral_gaussian_tilt_shift hv (b a) (hf.comp measurable_prodMk_left)

/-- The reciprocal of the positive likelihood factor is the opposite tilt
times its variance penalty. -/
theorem inv_gaussianTilt (v : ℝ≥0) (b z : ℝ) :
    (gaussianTilt v b z)⁻¹ =
      ENNReal.ofReal (Real.exp (b^2*(v : ℝ))) * gaussianTilt v (-b) z := by
  rw [gaussianTilt, gaussianTilt, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_neg, ← Real.exp_add]
  congr 2
  ring

/-- The inverse tilt has Gaussian expectation exactly its variance penalty. -/
theorem lintegral_inv_gaussianTilt {v : ℝ≥0} (hv : 0 < v) (b : ℝ) :
    (∫⁻ z, (gaussianTilt v b z)⁻¹ ∂gaussianReal 0 v) =
      ENNReal.ofReal (Real.exp (b^2*(v : ℝ))) := by
  simp_rw [inv_gaussianTilt]
  rw [lintegral_const_mul _ (by unfold gaussianTilt; fun_prop)]
  have h := lintegral_gaussian_tilt_shift hv (-b) (f := fun _ => 1) measurable_const
  simpa only [mul_one,lintegral_const,measure_univ] using congrArg
    (fun a : ℝ≥0∞ => ENNReal.ofReal (Real.exp (b^2*(v : ℝ))) * a) h

end InterlacingDiffusions.Stochastic.DriftTilt
