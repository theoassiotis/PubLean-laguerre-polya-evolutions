module
public import CauchyMoments.CayleyPhaseJacobian
public import CauchyMoments.CayleyConjugation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual base-law invariance under one-coordinate phases

The proved determinant scaling cancels the full entry Jacobian against
the literal endpoint determinant density. The actual Cayley phase formula,
measurability and null-pole removal yield the genuine left-phase map law
for the base probability pushforward. No Haar or general left-invariance
premise is supplied.
-/

public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped ENNReal
namespace CauchyMoments

theorem phaseBorderJacobian_mul_baseDensity_real {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    (1/(c-t*a)^2)^(n+1)*hermitianCauchyBaseDensity (n+1) (phaseHermitianBorder c t B a z)=
      hermitianCauchyBaseDensity (n+1) (hermitianBorder B a z) := by
  have he := det_one_add_sq_phaseHermitianBorder_mul c t hc B a z hd
  have hK := det_one_add_sq_re_pos
    (phaseHermitianBorder c t B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (phaseHermitianBorder c t B a z).isHermitian
  have hH := det_one_add_sq_re_pos
    (hermitianBorder B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hermitianBorder B a z).isHermitian
  unfold hermitianCauchyBaseDensity
  rw [Real.rpow_neg hK.le,Real.rpow_neg hH.le,Real.rpow_natCast,Real.rpow_natCast]
  rw [←he,mul_pow,_root_.one_div_pow,div_eq_mul_inv]
  field_simp

theorem phaseBorderJacobian_mul_baseDensity {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    phaseBorderJacobian n c t a*ENNReal.ofReal (hermitianCauchyBaseDensity (n+1)
      (phaseHermitianBorder c t B a z))=
        ENNReal.ofReal (hermitianCauchyBaseDensity (n+1) (hermitianBorder B a z)) := by
  rw [phaseBorderJacobian,←ENNReal.ofReal_mul (by positivity),
    phaseBorderJacobian_mul_baseDensity_real c t hc B a z hd]

theorem lintegral_cayleyBaseMeasure {N : ℕ} (g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ U,g U ∂cayleyBaseMeasure N)=
      ∫⁻ H,ENNReal.ofReal (hermitianCauchyBaseDensity N H)*g (hermitianCayley H)
        ∂hermitianEntryMeasure N := by
  rw [cayleyBaseMeasure,lintegral_map hg (continuous_hermitianCayley N).measurable,
    hermitianCauchyBaseMeasure]
  simpa only [Function.comp_def,Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul (hermitianEntryMeasure N)
      (continuous_hermitianCauchyBaseDensity N).measurable.ennreal_ofReal
      (hg.comp (continuous_hermitianCayley N).measurable)

/-- Actual left-phase invariance of the base Cayley probability law. -/
theorem lintegral_cayleyBaseMeasure_phase {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (g : Matrix.unitaryGroup (Fin (n+1)) ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ U,g (phaseUnitary n c t hc*U) ∂cayleyBaseMeasure (n+1))=
      ∫⁻ U,g U ∂cayleyBaseMeasure (n+1) := by
  have hleft : Measurable (fun H : HermitianMatrix (n+1) =>
      ENNReal.ofReal (hermitianCauchyBaseDensity (n+1) H)*
        g (phaseUnitary n c t hc*hermitianCayley H)) :=
    (continuous_hermitianCauchyBaseDensity (n+1)).measurable.ennreal_ofReal.mul
      (hg.comp (continuous_const.mul (continuous_hermitianCayley (n+1))).measurable)
  let F : HermitianMatrix (n+1) → ℝ≥0∞ := fun H =>
    ENNReal.ofReal (hermitianCauchyBaseDensity (n+1) H)*g (hermitianCayley H)
  have hF : Measurable F :=
    (continuous_hermitianCauchyBaseDensity (n+1)).measurable.ennreal_ofReal.mul
      (hg.comp (continuous_hermitianCayley (n+1)).measurable)
  have hL : Measurable (fun U : Matrix.unitaryGroup (Fin (n+1)) ℂ => phaseUnitary n c t hc*U) :=
    (continuous_const.mul continuous_id).measurable
  have hgL : Measurable (fun U : Matrix.unitaryGroup (Fin (n+1)) ℂ => g (phaseUnitary n c t hc*U)) := hg.comp hL
  rw [lintegral_cayleyBaseMeasure (fun U => g (phaseUnitary n c t hc*U)) hgL,
    lintegral_cayleyBaseMeasure g hg,
    lintegral_hermitianEntryMeasure_border_fubini n _ hleft]
  calc
    _ = ∫⁻ B,(∫⁻ a : ℝ,∫⁻ z : Fin n → ℂ,
        phaseBorderJacobian n c t a*F (phaseHermitianBorder c t B a z))
          ∂hermitianEntryMeasure n := by
      apply lintegral_congr
      intro B
      apply lintegral_congr_ae
      filter_upwards [ae_phaseMobius_denominator_ne_zero c t hc] with a ha
      apply lintegral_congr
      intro z
      dsimp only [F]
      rw [hermitianCayley_phaseHermitianBorder c t hc B a z ha,←mul_assoc,
        phaseBorderJacobian_mul_baseDensity c t hc B a z ha]
    _ = _ := lintegral_phaseHermitianBorder c t hc F hF

theorem map_cayleyBaseMeasure_phase {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1) :
    Measure.map (fun U => phaseUnitary n c t hc*U) (cayleyBaseMeasure (n+1))=
      cayleyBaseMeasure (n+1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hL : Measurable (fun U : Matrix.unitaryGroup (Fin (n+1)) ℂ => phaseUnitary n c t hc*U) :=
    (continuous_const.mul continuous_id).measurable
  rw [lintegral_map hg hL]
  exact lintegral_cayleyBaseMeasure_phase c t hc g hg

end CauchyMoments
end
