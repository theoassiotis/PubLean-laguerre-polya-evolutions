module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-! Discounted integration of a time primitive of a bounded Borel test. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace InterlacingDiffusions

/-- A bounded measurable test and its primitive satisfy the exact Laplace
identity. Fubini on the positive quadrant avoids differentiation of the test. -/
theorem laplace_primitive_of_bounded {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ q, ‖g q‖ ≤ C) {rate : ℝ} (hRate : 0 < rate) :
    IntegrableOn (fun r => Real.exp (-rate * r) * (∫ q in Ioc 0 r, g q)) (Ioi 0) ∧
      rate * (∫ r in Ioi 0, Real.exp (-rate * r) * (∫ q in Ioc 0 r, g q)) =
        ∫ r in Ioi 0, Real.exp (-rate * r) * g r := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let G : ℝ × ℝ → ℝ := A.indicator (fun p => Real.exp (-rate * p.2) * g p.1)
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hG : Measurable G := ((Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_snd)).mul (hg.comp measurable_fst)).indicator hA
  have hRow (q r : ℝ) : G (q,r) = (Ici q).indicator (fun t => Real.exp (-rate*t)*g q) r := rfl
  have hRowNorm (q r : ℝ) : ‖G (q,r)‖ =
      (Ici q).indicator (fun t => Real.exp (-rate*t)*‖g q‖) r := by
    rw [hRow]
    by_cases hr : r ∈ Ici q
    · simp only [indicator_of_mem hr, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp only [indicator_of_notMem hr, norm_zero]
  have hTail (q : ℝ) (hq : q ∈ Ioi (0 : ℝ)) (v : ℝ) :
      (∫ r, (Ici q).indicator (fun t => Real.exp (-rate*t)*v) r ∂μ) =
        (Real.exp (-rate*q)/rate)*v := by
    have hsub : Ici q ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_lt_of_le hq hr
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr hsub, integral_mul_const, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hRate), neg_div_neg_eq]
  have hi : Integrable G (μ.prod μ) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun q => ?_), ?_⟩
    · simpa only [hRow] using ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hRate) 0).mul_const
        (g q)).indicator measurableSet_Ici
    · apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hRate) 0).div_const rate).mul_bdd
        hg.norm.aestronglyMeasurable (ae_of_all _ fun q => by simpa only [norm_norm] using hC q) |>.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
      simp only [hRowNorm, hTail q hq]
  have hColumn (r : ℝ) : (∫ q, G (q,r) ∂μ) = Real.exp (-rate*r) * (∫ q in Ioc 0 r, g q) := by
    have hEq (q : ℝ) : G (q,r) = (Iic r).indicator (fun q' => Real.exp (-rate*r)*g q') q := rfl
    simp only [hEq, μ]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, show Ioi (0 : ℝ) ∩ Iic r = Ioc 0 r from rfl, integral_const_mul]
  have hrow : (∫ q, (∫ r, G (q,r) ∂μ) ∂μ) =
      (∫ q, Real.exp (-rate*q)*g q ∂μ) / rate := by
    calc
      _ = ∫ q, (Real.exp (-rate*q)/rate)*g q ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
        simp only [hRow, hTail q hq]
      _ = _ := by
        simp_rw [div_mul_eq_mul_div]
        rw [integral_div]
  constructor
  · simpa only [hColumn, IntegrableOn, μ] using hi.integral_prod_right
  · change rate * (∫ r, Real.exp (-rate*r) * (∫ q in Ioc 0 r, g q) ∂μ) =
      ∫ r, Real.exp (-rate*r)*g r ∂μ
    simp_rw [← hColumn]
    rw [← integral_integral_swap (f := fun q r => G (q,r)) hi, hrow]
    exact mul_div_cancel₀ _ hRate.ne'

end InterlacingDiffusions
