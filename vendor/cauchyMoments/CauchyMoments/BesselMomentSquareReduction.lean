module
public import CauchyMoments.BesselSquareShift
public import CauchyMoments.BesselMomentConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The corrected Proposition6.4 moment reduces to one actual square-Bessel integral.
This is a full-strip reduction, not yet the Weber/Gamma evaluation. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

/-- For the user-corrected density normalization, the three convergent
Bessel products combine to a single actual square integral. The source
strip suffices for every boundary term and denominator internally. -/
theorem integral_limitingBesselMoment_eq_square (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      (2*s/(y*(2*s+1-y)))*
        (∫ t : ℝ in Ioi 0,t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t) := by
  have h0 := integral_limitingBesselMoment_eq_three_products s y hs hy hys
  have h1 := integral_besselProduct_square_difference (s-1/2) y (by linarith) hy (by linarith)
  have h2 := integral_besselProduct_adjacent_eq_square (s-1/2) y (by linarith) hy (by linarith)
  have h3 := integral_besselProduct_gap_two (s-1/2) y (by linarith) hy (by linarith)
  rw [show s-1/2+1=s+1/2 by ring] at h1 h2 h3
  rw [show s-1/2+2=s+3/2 by ring] at h3
  rw [show 2*(s-1/2)+2-y=2*s+1-y by ring] at h2
  have hc : (∫ t : ℝ in Ioi 0,t^(-y)*realBesselJ (s+1/2) t*realBesselJ (s-1/2) t)=
      (∫ t : ℝ in Ioi 0,t^(-y)*realBesselJ (s-1/2) t*realBesselJ (s+1/2) t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring
  rw [hc] at h0
  have hM : (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      (∫ t : ℝ in Ioi 0,t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t)+
        ((y-2*s)/2)*(∫ t : ℝ in Ioi 0,t^(-y)*realBesselJ (s-1/2) t*realBesselJ (s+1/2) t) := by
    linarith only [h0,h1,h3]
  have hd : y*(2*s+1-y)≠0 := ne_of_gt (mul_pos (by linarith) (by linarith))
  have he := (eq_div_iff hd).mp (show
      (∫ t : ℝ in Ioi 0,t^(-y)*realBesselJ (s-1/2) t*realBesselJ (s+1/2) t)=
      (2*(y-1)*(∫ t : ℝ in Ioi 0,t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t))/(y*(2*s+1-y)) by
    rw [h2]
    ring)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd).mpr
  linear_combination (y*(2*s+1-y))*hM+((y-2*s)/2)*he

/-- The same actual source moment reduced to a square integral whose Mellin
exponent y+1 is always greater than two. This covers the entire source
strip without assuming an analytic-continuation principle. -/
theorem integral_limitingBesselMoment_eq_shifted_square (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      (s*(2*s+1+y)/(2*(y-1)))*
        (∫ t : ℝ in Ioi 0,t^(-y-1)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t) := by
  have h := integral_besselSquare_shift (s+1/2) (y-1) (by linarith) (by linarith) (by linarith)
  rw [show -(y-1)=1-y by ring,show -(y-1+2)= -y-1 by ring] at h
  rw [integral_limitingBesselMoment_eq_square s y hs hy hys,h]
  have hy0 : y≠0 := ne_of_gt (by linarith)
  have hym0 : y-1≠0 := ne_of_gt (by linarith)
  have hsy0 : 2*s+1-y≠0 := ne_of_gt (by linarith)
  field_simp [hy0,hym0,hsy0,show 1-y+s*2≠0 by linarith]
  ring

end CauchyMoments
end
