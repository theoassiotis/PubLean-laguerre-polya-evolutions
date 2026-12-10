module

public import InverseWishart.FiniteKernelDraft
public import InverseWishart.PositiveProduct
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The ordinary Bessel diagonal mass diverges by a lower bound of order 1/x. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace InverseWishart

open Draft

private noncomputable def regularBesselFactor (ν v : ℝ) : ℝ :=
  ((2 : ℝ)^ν)⁻¹ *
    (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-(v : ℂ) / 4)).re

private theorem continuous_regularBesselFactor (ν : ℝ) : Continuous (regularBesselFactor ν) := by
  have h : Continuous (Complex.regularizedHGFun 0 ({(ν : ℂ) + 1} : Multiset ℂ)) :=
    continuous_iff_continuousAt.mpr fun z => (Complex.analyticAt_regularizedHGFun_zero z).continuousAt
  have hg : Continuous (fun v : ℝ => -(v : ℂ) / 4) :=
    Complex.continuous_ofReal.neg.div_const 4
  exact (Complex.continuous_re.comp (h.comp hg)).const_mul _

private theorem regularBesselFactor_zero_pos (ν : ℝ) (hν : -1 < ν) :
    0 < regularBesselFactor ν 0 := by
  unfold regularBesselFactor
  have hΓ : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
  simp only [Complex.ofReal_zero, neg_zero, zero_div, Complex.regularizedHGFun_zero,
    Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Nat.factorial_zero,
    Nat.cast_one, Multiset.map_singleton, Nat.cast_zero, add_zero, Multiset.prod_singleton,
    one_mul, one_div, hΓ, Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))
    (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))

private noncomputable def besselSquare (ν v : ℝ) : ℝ := (besselJ ν (Real.sqrt v))^2

private theorem besselSquare_eq (ν : ℝ) {v : ℝ} (hv : 0 < v) :
    besselSquare ν v = v^ν * (regularBesselFactor ν v)^2 := by
  have hz : (Complex.ofReal (Real.sqrt v) / 2 : ℂ) = ((Real.sqrt v / 2 : ℝ) : ℂ) :=
    by push_cast; rfl
  have hz' : -(Complex.ofReal (Real.sqrt v) / 2 : ℂ)^2 = -(v : ℂ) / 4 := by
    rw [hz, ← Complex.ofReal_pow]
    have hq : (Real.sqrt v / 2)^2 = v / 4 := by
      rw [div_pow, Real.sq_sqrt hv.le]
      norm_num
    rw [hq]
    push_cast
    ring
  have he : besselJ ν (Real.sqrt v) = v ^ (ν / 2) * regularBesselFactor ν v := by
    unfold besselJ Complex.besselJ
    rw [hz', hz, ← Complex.ofReal_cpow (div_nonneg (Real.sqrt_nonneg v) (by norm_num)) ν]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Real.div_rpow (Real.sqrt_nonneg v) (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le]
    rw [show (1 / 2 : ℝ) * ν = ν / 2 by ring, div_eq_mul_inv]
    exact mul_assoc _ _ _
  unfold besselSquare
  rw [he, mul_pow, ← Real.rpow_mul_natCast hv.le, Nat.cast_ofNat,
    show ν / 2 * 2 = ν by ring]

private theorem intervalIntegrable_besselSquare (ν : ℝ) (hν : -1 < ν) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (besselSquare ν) volume 0 b := by
  have h : IntervalIntegrable (fun v : ℝ => v^ν * (regularBesselFactor ν v)^2) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' hν).mul_continuousOn
      ((continuous_regularBesselFactor ν).pow 2).continuousOn
  apply h.congr
  intro v hv
  rw [uIoc_of_le hb] at hv
  exact (besselSquare_eq ν hv.1).symm

private theorem integral_besselSquare_one_pos (ν : ℝ) (hν : -1 < ν) :
    0 < ∫ v in (0 : ℝ)..1, besselSquare ν v := by
  let H := regularBesselFactor ν
  have hH : ∀ᶠ v in nhds 0, 0 < H v :=
    (tendsto_order.mp (continuous_regularBesselFactor ν).continuousAt.tendsto).1 0
      (regularBesselFactor_zero_pos ν hν)
  obtain ⟨d, hd, hHd⟩ := Metric.mem_nhds_iff.mp hH
  let a := min (1 : ℝ) d
  have ha : 0 < a := lt_min zero_lt_one hd
  have h₁ : 0 < ∫ v in (0 : ℝ)..a, besselSquare ν v := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_besselSquare ν hν ha.le) _ ha
    intro v hv
    have hvd : v < d := hv.2.trans_le (min_le_right _ _)
    have hHv : 0 < H v := hHd (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv.1]
      exact hvd)
    rw [besselSquare_eq ν hv.1]
    exact mul_pos (Real.rpow_pos_of_pos hv.1 _) (sq_pos_of_pos hHv)
  refine h₁.trans_le (intervalIntegral.integral_mono_interval le_rfl ha.le (min_le_left _ _) ?_ ?_)
  · exact Eventually.of_forall fun v => sq_nonneg _
  · exact intervalIntegrable_besselSquare ν hν zero_le_one

private noncomputable def diagonalExtended (ν x : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..x, besselSquare ν v) / (4 * x)

private theorem besselKernel_diag_eq (ν : ℝ) (x : Positive) :
    besselKernel ν x x = diagonalExtended ν x.val := by
  unfold besselKernel diagonalExtended
  rw [ite_eq_left rfl]
  have h := intervalIntegral.mul_integral_comp_mul_right
    (a := (0 : ℝ)) (b := 1) (f := besselSquare ν) x.val
  rw [zero_mul, one_mul] at h
  change (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..1, besselSquare ν (t * x.val)) =
    (∫ v in (0 : ℝ)..x.val, besselSquare ν v) / (4 * x.val)
  rw [← h]
  field_simp [x.property.ne']
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (besselSquare ν) (mul_comm t x.val)

private theorem continuousOn_diagonalExtended (ν : ℝ) (hν : -1 < ν) {R : ℝ} (hR : 1 ≤ R) :
    ContinuousOn (diagonalExtended ν) (Icc 1 R) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_besselSquare ν hν hR₀) (a := (0 : ℝ)) left_mem_uIcc
  rw [uIcc_of_le hR₀] at hc
  apply (hc.mono (Icc_subset_Icc_left zero_le_one)).div
    (continuous_const.mul continuous_id).continuousOn
  intro x hx
  exact mul_ne_zero (by norm_num) (zero_lt_one.trans_le hx.1).ne'

private theorem diagonalMass_eq_real (ν R : ℝ) :
    (∫ x in {x : Positive | 1 ≤ x.val ∧ x.val ≤ R}, besselKernel ν x x ∂positiveLebesgue) =
      ∫ x in Icc 1 R, diagonalExtended ν x := by
  let e := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hm : (positiveLebesgue.restrict ((Subtype.val : Positive → ℝ) ⁻¹' Icc 1 R)).map
      Subtype.val = (volume : Measure ℝ).restrict (Icc 1 R) := by
    have hsub : Icc (1 : ℝ) R ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans_le hx.1
    rw [← e.restrict_map, positiveLebesgue_map_coe, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub]
  rw [← hm, e.integral_map]
  exact integral_congr_ae (Eventually.of_forall (besselKernel_diag_eq ν))

/-- The Bessel process input needed for Proposition 4.4, derived from its diagonal
integral and the regularized hypergeometric expression in Mathlib. -/
theorem besselDiagonalMassDiverges : BesselDiagonalMassDiverges := by
  intro ν hν
  let c := (1 / 4 : ℝ) * ∫ v in (0 : ℝ)..1, besselSquare ν v
  have hc : 0 < c := mul_pos (by norm_num) (integral_besselSquare_one_pos ν hν)
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_atTop.mp (Real.tendsto_log_atTop.const_mul_atTop hc) B] with R hR hB
  rw [diagonalMass_eq_real, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hR]
  have hlow : ∀ x ∈ Icc (1 : ℝ) R, c * x⁻¹ ≤ diagonalExtended ν x := by
    intro x hx
    have hx₀ := zero_lt_one.trans_le hx.1
    have hI := intervalIntegral.integral_mono_interval le_rfl zero_le_one hx.1
      (Eventually.of_forall fun v => sq_nonneg (besselJ ν (Real.sqrt v)))
      (intervalIntegrable_besselSquare ν hν hx₀.le)
    have he : c * x⁻¹ = (∫ v in (0 : ℝ)..1, besselSquare ν v) / (4 * x) := by
      dsimp [c]
      field_simp [hx₀.ne']
    rw [he, diagonalExtended]
    exact div_le_div_of_nonneg_right hI (by positivity)
  have hInv : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 R) :=
    continuousOn_id.inv₀ (fun x hx => (zero_lt_one.trans_le hx.1).ne')
  have hInt : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume 1 R :=
    (hInv.const_mul c).intervalIntegrable_of_Icc hR
  have hI := intervalIntegral.integral_mono_on hR hInt
    ((continuousOn_diagonalExtended ν hν hR).intervalIntegrable_of_Icc hR) hlow
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR),
    div_one] at hI
  exact hB.trans hI

end InverseWishart
