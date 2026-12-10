module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Uniform concentration of an independent Gaussian increment in an
interval with a random centre. The interval radius is linear in the variance. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- A Gaussian of positive variance `v` assigns mass at most
`2 * K * sqrt v` to every interval of radius `K * v`. -/
theorem gaussianReal_small_interval {v : ℝ≥0} (hv : 0 < v)
    {K : ℝ} (hK : 0 ≤ K) (c : ℝ) :
    gaussianReal 0 v {z | |z-c| ≤ K * (v : ℝ)} ≤
      ENNReal.ofReal (2*K*Real.sqrt v) := by
  have hv' : 0 < (v : ℝ) := hv
  have hK' : 0 ≤ K * (v : ℝ) := mul_nonneg hK v.coe_nonneg
  have hS : {z : ℝ | |z-c| ≤ K * (v : ℝ)} = Icc (c-K*(v : ℝ)) (c+K*(v : ℝ)) := by
    ext z
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  rw [hS, gaussianReal_apply _ hv.ne']
  calc
    _ ≤ ∫⁻ z in Icc (c-K*(v : ℝ)) (c+K*(v : ℝ)), ENNReal.ofReal (Real.sqrt v)⁻¹ := by
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      rw [gaussianPDFReal]
      have hexp : Real.exp (-(z-0)^2 / (2*(v : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hroot : Real.sqrt (v : ℝ) ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have hp : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hv'.le
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans
        (inv_anti₀ (Real.sqrt_pos.2 hv') hroot)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      congr 1
      have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hv').ne'
      have hsq := Real.sq_sqrt hv'.le
      field_simp
      nlinarith [congrArg (fun y : ℝ => (2*K)*y) hsq]

/-- The same uniform Gaussian bound holds with an independent random centre. -/
theorem independent_gaussian_small_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U Z : Ω → ℝ}
    (hU : Measurable U) (hZ : Measurable Z) (hI : IndepFun U Z P)
    {v : ℝ≥0} (hv : 0 < v) (hG : Measure.map Z P = gaussianReal 0 v)
    {K : ℝ} (hK : 0 ≤ K) :
    P {ω | |Z ω-U ω| ≤ K*(v : ℝ)} ≤ ENNReal.ofReal (2*K*Real.sqrt v) := by
  let S : Set (ℝ × ℝ) := {q | |q.2-q.1| ≤ K*(v : ℝ)}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  calc
    _ = Measure.map (fun ω => (U ω,Z ω)) P S := (Measure.map_apply (hU.prodMk hZ) hS).symm
    _ = ∫⁻ x, gaussianReal 0 v (Prod.mk x ⁻¹' S) ∂Measure.map U P := by
      rw [hI.map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable,hG,Measure.prod_apply hS]
    _ ≤ _ := by
      calc
        _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2*K*Real.sqrt v) ∂Measure.map U P :=
          lintegral_mono (fun x => gaussianReal_small_interval hv hK x)
        _ = _ := by simp

end InterlacingDiffusions.Stochastic
