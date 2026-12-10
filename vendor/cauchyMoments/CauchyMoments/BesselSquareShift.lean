module
public import CauchyMoments.BesselProductRelations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A proved Mellin-exponent shift for actual square-Bessel integrals.
For the source orders this moves the whole target strip to exponents greater than two. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

/-- A downward shift of the actual square Mellin integral, with all
integration-by-parts inputs established internally. -/
theorem integral_besselSquare_shift (b l : ℝ) (hb : 1<b) (hl : 0<l) (hlb : l<2*b-1) :
    (∫ x : ℝ in Ioi 0,x^(-l)*realBesselJ b x*realBesselJ b x)=
      ((l+1)*(4*b^2-(l+1)^2)/(4*l))*
        (∫ x : ℝ in Ioi 0,x^(-(l+2))*realBesselJ b x*realBesselJ b x) := by
  have h1 := integral_besselProduct_adjacent_eq_square (b-1) (l+1) (by linarith) (by linarith) (by linarith)
  have h2 := integral_besselProduct_adjacent_eq_shifted_square (b-1) (l+1) (by linarith) (by linarith) (by linarith)
  rw [show b-1+1=b by ring,show 1-(l+1)= -l by ring] at h1
  rw [show b-1+1=b by ring,show -(l+1)-1= -(l+2) by ring] at h2
  have hd : (l+1)*(2*(b-1)+2-(l+1))≠0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  have he := (eq_div_iff hd).mp (show
      (∫ x : ℝ in Ioi 0,x^(-(l+1))*realBesselJ (b-1) x*realBesselJ b x)=
        (2*((l+1)-1)*(∫ x : ℝ in Ioi 0,x^(-l)*realBesselJ b x*realBesselJ b x))/
          ((l+1)*(2*(b-1)+2-(l+1))) by rw [h1]; ring)
  have hl0 : 4*l≠0 := by positivity
  rw [show ((l+1)*(4*b^2-(l+1)^2)/(4*l))*
      (∫ x : ℝ in Ioi 0,x^(-(l+2))*realBesselJ b x*realBesselJ b x)=
      ((l+1)*(4*b^2-(l+1)^2)*(∫ x : ℝ in Ioi 0,x^(-(l+2))*realBesselJ b x*realBesselJ b x))/(4*l) by ring]
  apply (eq_div_iff hl0).mpr
  linear_combination -2*he+((l+1)*(2*b-l-1))*h2

end CauchyMoments
end
