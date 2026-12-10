module
public import CauchyMoments.CayleyPhaseMeasurability
public import CauchyMoments.ComplexScalarIntegration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact entry-coordinate phase Jacobian

Tonelli reverses the actual border-coordinate integrations. Translation in
the Hermitian tail, complex border scaling, and the real fractional-linear
Jacobian then prove the full entry integral identity with factor
(1/(c-ta)²)^(n+1). Both pole exceptions are discharged by proved null sets.
The final root assumes only measurability of the actual nonnegative test.
-/

public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped ENNReal
namespace CauchyMoments

@[expose] def phaseBorderJacobian (n : ℕ) (c t a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1/(c-t*a)^2)^(n+1))

theorem measurable_phaseBorderJacobian (n : ℕ) (c t : ℝ) : Measurable (phaseBorderJacobian n c t) := by
  unfold phaseBorderJacobian
  fun_prop

theorem normSq_phaseBorderScale (c t a : ℝ) (hc : c^2+t^2=1) :
    Complex.normSq (star (phaseScalar c t)/((c-t*a:ℝ):ℂ))=1/(c-t*a)^2 := by
  change Complex.normSq ((starRingEnd ℂ) (phaseScalar c t)/((c-t*a:ℝ):ℂ))=_
  rw [Complex.normSq_div,Complex.normSq_conj,phaseScalar_normSq c t hc,Complex.normSq_ofReal]
  rw [pow_two]

theorem lintegral_hermitian_border_reverse {n : ℕ}
    (f : HermitianMatrix n × (ℝ × (Fin n → ℂ)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ B,(∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,f (B,(a,z))) ∂hermitianEntryMeasure n)=
      ∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,(∫⁻ B,f (B,(a,z)) ∂hermitianEntryMeasure n) := by
  have hi (B : HermitianMatrix n) : (∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,f (B,(a,z)))=
      ∫⁻ az : ℝ × (Fin n → ℂ),f (B,az) :=
    (lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable).symm
  simp_rw [hi]
  rw [←lintegral_prod _ hf.aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
  change (∫⁻ az : ℝ × (Fin n → ℂ),(∫⁻ B,f (B,az) ∂hermitianEntryMeasure n)
    ∂(volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))=_
  exact lintegral_prod _ hf.lintegral_prod_left'.aemeasurable

theorem lintegral_hermitianEntryMeasure_border_reverse (n : ℕ)
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ H,F H ∂hermitianEntryMeasure (n+1))=
      ∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,(∫⁻ B,F (hermitianBorder B a z) ∂hermitianEntryMeasure n) := by
  rw [lintegral_hermitianEntryMeasure_border_fubini n F hF]
  exact lintegral_hermitian_border_reverse
    (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) => F (hermitianBorder p.1 p.2.1 p.2.2))
    (hF.comp (hermitianBorderMeasurableEquiv n).symm.measurable)

theorem lintegral_phaseHermitianBorder_translation {n : ℕ} (c t a : ℝ) (z : Fin n → ℂ)
    (F : HermitianMatrix (n+1) → ℝ≥0∞) :
    (∫⁻ B,F (phaseHermitianBorder c t B a z) ∂hermitianEntryMeasure n)=
      ∫⁻ B,F (hermitianBorder B (phaseMobius c t a)
        (fun i => (star (phaseScalar c t)/((c-t*a:ℝ):ℂ))*z i)) ∂hermitianEntryMeasure n := by
  exact lintegral_add_right_eq_self (μ := hermitianEntryMeasure n)
    (fun B => F (hermitianBorder B (phaseMobius c t a)
      (fun i => (star (phaseScalar c t)/((c-t*a:ℝ):ℂ))*z i)))
    ((t/(c-t*a)) • hermitianRankOne z)

theorem lintegral_phaseHermitianBorder_fiber {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (a : ℝ) (hd : c-t*a≠0) (F : HermitianMatrix (n+1) → ℝ≥0∞) :
    (∫⁻ z : Fin n → ℂ,phaseBorderJacobian n c t a*
      (∫⁻ B,F (phaseHermitianBorder c t B a z) ∂hermitianEntryMeasure n))=
      ENNReal.ofReal (1/(c-t*a)^2)*(∫⁻ z : Fin n → ℂ,
        ∫⁻ B,F (hermitianBorder B (phaseMobius c t a) z) ∂hermitianEntryMeasure n) := by
  let q : ℂ := star (phaseScalar c t)/((c-t*a:ℝ):ℂ)
  have hn : Complex.normSq q=1/(c-t*a)^2 := normSq_phaseBorderScale c t a hc
  have hj : 0<1/(c-t*a)^2 := one_div_pos.mpr (sq_pos_of_ne_zero hd)
  have hq : q≠0 := by
    intro he
    rw [he,map_zero] at hn
    exact hj.ne' hn.symm
  simp_rw [lintegral_phaseHermitianBorder_translation]
  let g : (Fin n → ℂ) → ℝ≥0∞ := fun z =>
    ∫⁻ B,F (hermitianBorder B (phaseMobius c t a) z) ∂hermitianEntryMeasure n
  have he (z : Fin n → ℂ) :
      phaseBorderJacobian n c t a*g (q • z)=
        ENNReal.ofReal (1/(c-t*a)^2)*(ENNReal.ofReal (Complex.normSq q^n)*g (q • z)) := by
    rw [phaseBorderJacobian,pow_succ,ENNReal.ofReal_mul (by positivity),hn]
    ring
  change (∫⁻ z : Fin n → ℂ,phaseBorderJacobian n c t a*g (q • z))=_
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_complex_smul n q hq]

/-- The actual entry-coordinate Jacobian for a one-coordinate phase rotation.
Translation, complex scaling and the real Möbius Jacobian are all discharged. -/
theorem lintegral_phaseHermitianBorder {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ B,(∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,
      phaseBorderJacobian n c t a*F (phaseHermitianBorder c t B a z)) ∂hermitianEntryMeasure n)=
        ∫⁻ H,F H ∂hermitianEntryMeasure (n+1) := by
  have hm : Measurable (fun p : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      phaseBorderJacobian n c t p.2.1*F (phaseHermitianBorder c t p.1 p.2.1 p.2.2)) :=
    ((measurable_phaseBorderJacobian n c t).comp measurable_snd.fst).mul
      (hF.comp (measurable_phaseHermitianBorder n c t))
  rw [lintegral_hermitian_border_reverse _ hm]
  have he (a : ℝ) (z : Fin n → ℂ) :
      (∫⁻ B,phaseBorderJacobian n c t a*F (phaseHermitianBorder c t B a z)
        ∂hermitianEntryMeasure n)=phaseBorderJacobian n c t a*
          (∫⁻ B,F (phaseHermitianBorder c t B a z) ∂hermitianEntryMeasure n) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp_rw [he]
  calc
    _ = ∫⁻ a : ℝ,ENNReal.ofReal (1/(c-t*a)^2)*(∫⁻ z : Fin n → ℂ,
        ∫⁻ B,F (hermitianBorder B (phaseMobius c t a) z) ∂hermitianEntryMeasure n) := by
      apply lintegral_congr_ae
      filter_upwards [ae_phaseMobius_denominator_ne_zero c t hc] with a ha
      exact lintegral_phaseHermitianBorder_fiber c t hc a ha F
    _ = ∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,(∫⁻ B,F (hermitianBorder B a z) ∂hermitianEntryMeasure n) :=
      lintegral_phaseMobius c t hc (fun a =>
        ∫⁻ z : Fin n → ℂ,∫⁻ B,F (hermitianBorder B a z) ∂hermitianEntryMeasure n)
    _ = _ := (lintegral_hermitianEntryMeasure_border_reverse n F hF).symm

end CauchyMoments
end
