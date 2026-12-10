module
public import CauchyMoments.BesselSquareWeber
public import CauchyMoments.BesselMomentSquareReduction
public import CauchyMoments.BesselMomentConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Proposition6.4, equation48, for the actual user-corrected limiting density.
The full source strip is handled by the proved square-exponent shift. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

/-- Equation48 of arXiv:2009.04752v2, with the 1/pi
normalization in Theorem6.1. This evaluates the actual density integral on
its full source strip; every endpoint, Fubini and Weber input is proved. -/
theorem integral_limitingBesselMoment_eq_gamma (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      s*Real.Gamma ((y-1)/2)*Real.Gamma (s+(1-y)/2)/
        (4*Real.sqrt Real.pi*Real.Gamma (y/2+1)*Real.Gamma (s+(1+y)/2)) := by
  have h1 := Real.Gamma_add_one (ne_of_gt (show 0<(y-1)/2 by linarith))
  have h2 := Real.Gamma_add_one (ne_of_gt (show 0<s+(1+y)/2 by linarith))
  rw [integral_limitingBesselMoment_eq_shifted_square s y hs hy hys,
    show -y-1= -(y+1) by ring,
    integral_besselSquare_weber (s+1/2) (y+1) (by linarith) (by linarith) (by linarith),
    show (y+1)/2=(y-1)/2+1 by ring,h1,
    show s+1/2+(1-(y+1))/2=s+(1-y)/2 by ring,
    show ((y+1)+1)/2=y/2+1 by ring,
    show s+1/2+(1+(y+1))/2=(s+(1+y)/2)+1 by ring,h2]
  have hym : y-1≠0 := ne_of_gt (by linarith)
  have hsp : s+(1+y)/2≠0 := ne_of_gt (by linarith)
  have hG : Real.Gamma (s+(1+y)/2)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGy : Real.Gamma (y/2+1)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- Proposition6.4 as equality to the literal Gamma value recorded from
the source. The actual integral is absolutely convergent on this domain. -/
theorem integral_limitingBesselMoment_eq_value (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=limitingBesselMomentValue s y :=
  integral_limitingBesselMoment_eq_gamma s y hs hy hys

end CauchyMoments
end
