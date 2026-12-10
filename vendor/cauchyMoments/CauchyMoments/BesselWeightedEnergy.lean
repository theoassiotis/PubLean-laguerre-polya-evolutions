module
public import CauchyMoments.BesselProductBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Weighted adjacent-product and energy derivatives with actual vanishing boundary terms. -/

public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

theorem hasDerivAt_weighted_adjacentBesselProduct (a y x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t^(1-y)*realBesselJ a t*realBesselJ (a+1) t)
      (x^(1-y)*realBesselJ a x*realBesselJ a x-
        x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x-
        y*(x^(-y)*realBesselJ a x*realBesselJ (a+1) x)) x := by
  have hr := Real.hasDerivAt_rpow_const (p := 1-y) (Or.inl hx.ne')
  have h := (hr.mul (hasDerivAt_realBesselJ a x hx)).mul
    (hasDerivAt_realBesselJ_succ a x ha hx)
  convert h using 1
  dsimp only [Pi.mul_apply]
  have hp : x^(1-y)=x^(-y)*x := by
    rw [←Real.rpow_add_one hx.ne']
    congr 1
    ring
  rw [show 1-y-1= -y by ring,hp]
  field_simp
  ring

/-- The actual weighted upper-order square derivative, used to shift the
square Mellin exponent without analytic continuation. -/
theorem hasDerivAt_weighted_besselSquare (a y x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t^(-y)*realBesselJ (a+1) t*realBesselJ (a+1) t)
      (2*(x^(-y)*realBesselJ a x*realBesselJ (a+1) x)-
        (y+2*a+2)*(x^(-y-1)*realBesselJ (a+1) x*realBesselJ (a+1) x)) x := by
  have hr := Real.hasDerivAt_rpow_const (p := -y) (Or.inl hx.ne')
  have hb := hasDerivAt_realBesselJ_succ a x ha hx
  have h := (hr.mul hb).mul hb
  convert h using 1
  dsimp only [Pi.mul_apply]
  have hp : x^(-y)=x^(-y-1)*x := by
    rw [←Real.rpow_add_one hx.ne']
    congr 1
    ring
  rw [hp]
  field_simp
  ring

theorem hasDerivAt_weighted_adjacentBesselEnergy (a y x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t^(1-y)*adjacentBesselEnergy a t)
      ((1-y)*(x^(1-y)*realBesselJ a x*realBesselJ a x+
        x^(1-y)*realBesselJ (a+1) x*realBesselJ (a+1) x)+
        y*(2*a+1)*(x^(-y)*realBesselJ a x*realBesselJ (a+1) x)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := 1-y) (Or.inl hx.ne')).mul
    (hasDerivAt_adjacentBesselEnergy a x ha hx)
  convert h using 1
  have hp : x^(1-y)=x^(-y)*x := by
    rw [←Real.rpow_add_one hx.ne']
    congr 1
    ring
  rw [show 1-y-1= -y by ring,hp]
  unfold adjacentBesselEnergy
  field_simp
  ring

theorem weighted_adjacentBesselEnergy_eq_products (a y x : ℝ) (hx : 0<x) :
    x^(1-y)*adjacentBesselEnergy a x=
      x^(2-y)*realBesselJ a x*realBesselJ a x+
      x^(2-y)*realBesselJ (a+1) x*realBesselJ (a+1) x-
      (2*a+1)*(x^(1-y)*realBesselJ a x*realBesselJ (a+1) x) := by
  have hp : x^(2-y)=x^(1-y)*x := by
    rw [←Real.rpow_add_one hx.ne']
    congr 1
    ring
  unfold adjacentBesselEnergy
  rw [hp]
  ring

theorem tendsto_weighted_adjacentBesselEnergy_zero (a y : ℝ) (hya : y<2*a+2) :
    Tendsto (fun x : ℝ => x^(1-y)*adjacentBesselEnergy a x) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_weighted_besselProduct_zero a a (2-y) (by linarith)
  have h2 := tendsto_weighted_besselProduct_zero (a+1) (a+1) (2-y) (by linarith)
  have h3 := tendsto_weighted_besselProduct_zero a (a+1) (1-y) (by linarith)
  have h := (h1.add h2).sub (h3.const_mul (2*a+1))
  simp only [add_zero,mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (weighted_adjacentBesselEnergy_eq_products a y x hx).symm

theorem tendsto_weighted_adjacentBesselEnergy_atTop (a y : ℝ) (ha : 0<a) (hy : 1<y) :
    Tendsto (fun x : ℝ => x^(1-y)*adjacentBesselEnergy a x) atTop (𝓝 0) := by
  have h1 := tendsto_weighted_besselProduct_atTop a a (2-y) ha ha (by linarith)
  have h2 := tendsto_weighted_besselProduct_atTop (a+1) (a+1) (2-y) (by linarith) (by linarith) (by linarith)
  have h3 := tendsto_weighted_besselProduct_atTop a (a+1) (1-y) ha (by linarith) (by linarith)
  have h := (h1.add h2).sub (h3.const_mul (2*a+1))
  simp only [add_zero,mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (weighted_adjacentBesselEnergy_eq_products a y x hx).symm

end CauchyMoments
end
