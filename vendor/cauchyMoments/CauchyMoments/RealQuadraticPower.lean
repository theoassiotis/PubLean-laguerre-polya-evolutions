module
public import CauchyMoments.PseudoJacobiMellin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The actual real quadratic-power integral used in the half-line Sonine representation. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integrableOn_quadraticPower (v : ℝ) (hv : 1/2<v) :
    IntegrableOn (fun t : ℝ => (1+t^2)^(-v)) (Ioi 0) := by
  have h := integrableOn_cauchyRpow v 0 (by norm_num) (by linarith)
  simpa only [Real.rpow_zero,one_mul,cauchyWeight] using h

theorem integral_quadraticPower (v : ℝ) (hv : 1/2<v) :
    (∫ t : ℝ in Ioi 0,(1+t^2)^(-v))=
      Real.sqrt Real.pi*Real.Gamma (v-1/2)/(2*Real.Gamma v) := by
  have h := integral_cauchyRpow v 0 (by norm_num) (by linarith)
  norm_num only [zero_add] at h
  rw [Real.Gamma_one_half_eq] at h
  simpa only [Real.rpow_zero,one_mul,cauchyWeight] using h

end CauchyMoments
end
