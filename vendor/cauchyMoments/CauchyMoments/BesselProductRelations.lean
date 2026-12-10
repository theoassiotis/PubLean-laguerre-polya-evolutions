module
public import CauchyMoments.BesselWeightedEnergy
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Actual convergent Bessel-product integral relations on the full source strip.
All derivative integrability and endpoint limits are proved internally. -/

public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CauchyMoments

private theorem integral_Ioi_derivative_zero {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ioi (0:ℝ),HasDerivAt f (g x) x)
    (hi : IntegrableOn g (Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (ht : Tendsto f atTop (𝓝 0)) :
    (∫ x : ℝ in Ioi 0,g x)=0 := by
  have h := integral_Ioi_deriv_mul_eq_sub (u := f) (u' := g)
    (v := fun _ : ℝ => (1:ℝ)) (v' := fun _ => (0:ℝ)) hd
    (fun x _ => hasDerivAt_const x (1:ℝ))
    (by simpa only [Pi.mul_def,Pi.add_def,mul_one,mul_zero,add_zero] using hi)
    (by simpa only [Pi.mul_def,mul_one] using h0)
    (by simpa only [Pi.mul_def,mul_one] using ht)
  simpa only [mul_one,mul_zero,add_zero,sub_self] using h

/-- Integrating the actual derivative of x^(1-y) J_a J_(a+1).
The strict source strip makes both boundary terms vanish. -/
theorem integral_besselProduct_square_difference (a y : ℝ) (ha : 0<a)
    (hy : 1<y) (hya : y<2*a+2) :
    (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ a x*realBesselJ a x)-
      (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x)=
      y*(∫ x : ℝ in Ioi 0,x^(-y)*realBesselJ a x*realBesselJ (a+1) x) := by
  have hA := integrableOn_besselProduct a a (y-1) ha ha (by linarith) (by linarith)
  have hB := integrableOn_besselProduct (a+1) (a+1) (y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hC := integrableOn_besselProduct a (a+1) y ha (by linarith) (by linarith) (by linarith)
  rw [show -(y-1)=1-y by ring] at hA hB
  have h := integral_Ioi_derivative_zero
    (fun x hx => hasDerivAt_weighted_adjacentBesselProduct a y x ha hx)
    ((hA.sub hB).sub (hC.const_mul y))
    (tendsto_weighted_besselProduct_zero a (a+1) (1-y) (by linarith))
    (tendsto_weighted_besselProduct_atTop a (a+1) (1-y) ha (by linarith) (by linarith))
  have he := integral_sub (hA.sub hB) (hC.const_mul y)
  dsimp only [Pi.sub_apply] at he
  rw [he,integral_sub hA hB,integral_const_mul] at h
  linarith only [h]

/-- Integrating the actual weighted adjacent energy gives a second
independent identity between the two square integrals and the cross integral. -/
theorem integral_besselProduct_weighted_energy (a y : ℝ) (ha : 0<a)
    (hy : 1<y) (hya : y<2*a+2) :
    (y-1)*((∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ a x*realBesselJ a x)+
      (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x))=
      y*(2*a+1)*(∫ x : ℝ in Ioi 0,x^(-y)*realBesselJ a x*realBesselJ (a+1) x) := by
  have hA := integrableOn_besselProduct a a (y-1) ha ha (by linarith) (by linarith)
  have hB := integrableOn_besselProduct (a+1) (a+1) (y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hC := integrableOn_besselProduct a (a+1) y ha (by linarith) (by linarith) (by linarith)
  rw [show -(y-1)=1-y by ring] at hA hB
  have h := integral_Ioi_derivative_zero
    (fun x hx => hasDerivAt_weighted_adjacentBesselEnergy a y x ha hx)
    (((hA.add hB).const_mul (1-y)).add (hC.const_mul (y*(2*a+1))))
    (tendsto_weighted_adjacentBesselEnergy_zero a y hya)
    (tendsto_weighted_adjacentBesselEnergy_atTop a y ha hy)
  have he := integral_add ((hA.add hB).const_mul (1-y)) (hC.const_mul (y*(2*a+1)))
  dsimp only [Pi.add_apply] at he
  rw [he,integral_const_mul,integral_add hA hB,integral_const_mul] at h
  linarith only [h]

/-- Actual cross-product Mellin integral as a rational multiple of one
actual square-Bessel integral, throughout the full strict source strip. -/
theorem integral_besselProduct_adjacent_eq_square (a y : ℝ) (ha : 0<a)
    (hy : 1<y) (hya : y<2*a+2) :
    (∫ x : ℝ in Ioi 0,x^(-y)*realBesselJ a x*realBesselJ (a+1) x)=
      (2*(y-1)/(y*(2*a+2-y)))*
        (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x) := by
  have h1 := integral_besselProduct_square_difference a y ha hy hya
  have h2 := integral_besselProduct_weighted_energy a y ha hy hya
  have hd : y*(2*a+2-y)≠0 := ne_of_gt (mul_pos (by linarith) (by linarith))
  have he : (2*(y-1)/(y*(2*a+2-y)))*
      (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x)=
      (2*(y-1)*(∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x))/(y*(2*a+2-y)) := by ring
  rw [he]
  apply (eq_div_iff hd).mpr
  linear_combination (y-1)*h1-h2

/-- The third actual integration-by-parts identity shifts the upper square
integral's Mellin exponent by two. -/
theorem integral_besselProduct_adjacent_eq_shifted_square (a y : ℝ) (ha : 0<a)
    (hy : 1<y) (hya : y<2*a+2) :
    2*(∫ x : ℝ in Ioi 0,x^(-y)*realBesselJ a x*realBesselJ (a+1) x)=
      (y+2*a+2)*(∫ x : ℝ in Ioi 0,x^(-y-1)*realBesselJ (a+1) x*realBesselJ (a+1) x) := by
  have hC := integrableOn_besselProduct a (a+1) y ha (by linarith) (by linarith) (by linarith)
  have hD := integrableOn_besselProduct (a+1) (a+1) (y+1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show -(y+1)= -y-1 by ring] at hD
  have h := integral_Ioi_derivative_zero
    (fun x hx => hasDerivAt_weighted_besselSquare a y x ha hx)
    ((hC.const_mul 2).sub (hD.const_mul (y+2*a+2)))
    (tendsto_weighted_besselProduct_zero (a+1) (a+1) (-y) (by linarith))
    (tendsto_weighted_besselProduct_atTop (a+1) (a+1) (-y) (by linarith) (by linarith) (by linarith))
  rw [integral_sub (hC.const_mul 2) (hD.const_mul (y+2*a+2)),integral_const_mul,integral_const_mul] at h
  linarith only [h]

/-- The pointwise adjacent recurrence integrated with all three terms
absolutely integrable on the full source strip. -/
theorem integral_besselProduct_gap_two (a y : ℝ) (ha : 0<a)
    (hy : 1<y) (hya : y<2*a+2) :
    (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ (a+2) x*realBesselJ a x)=
      2*(a+1)*(∫ x : ℝ in Ioi 0,x^(-y)*realBesselJ a x*realBesselJ (a+1) x)-
        (∫ x : ℝ in Ioi 0,x^(1-y)*realBesselJ a x*realBesselJ a x) := by
  have hA := integrableOn_besselProduct a a (y-1) ha ha (by linarith) (by linarith)
  have hC := integrableOn_besselProduct a (a+1) y ha (by linarith) (by linarith) (by linarith)
  rw [show -(y-1)=1-y by ring] at hA
  calc
    _ = ∫ x : ℝ in Ioi 0,
        2*(a+1)*(x^(-y)*realBesselJ a x*realBesselJ (a+1) x)-
          x^(1-y)*realBesselJ a x*realBesselJ a x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      have hr := realBesselJ_recurrence a x ha hx
      have hp : x^(1-y)=x^(-y)*x := by
        rw [←Real.rpow_add_one hx.ne']
        congr 1
        ring
      rw [hp]
      rw [eq_sub_iff_add_eq] at hr
      have he : realBesselJ (a+2) x=2*(a+1)/x*realBesselJ (a+1) x-realBesselJ a x := by
        linarith only [hr]
      rw [he]
      field_simp [ne_of_gt hx]
    _ = _ := by rw [integral_sub (hC.const_mul (2*(a+1))) hA,integral_const_mul]

end CauchyMoments
end
