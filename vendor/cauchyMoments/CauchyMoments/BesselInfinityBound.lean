module
public import CauchyMoments.BesselRecurrence
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A monotone modified energy gives the actual positive-order Bessel decay at infinity. -/

public section
noncomputable section
open Set
namespace CauchyMoments

@[expose] def adjacentBesselEnergy (a x : ℝ) : ℝ :=
  x*((realBesselJ a x)^2+(realBesselJ (a+1) x)^2)-
    (2*a+1)*realBesselJ a x*realBesselJ (a+1) x

theorem hasDerivAt_adjacentBesselEnergy (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (adjacentBesselEnergy a)
      ((2*a+1)*realBesselJ a x*realBesselJ (a+1) x/x) x := by
  have hf := hasDerivAt_realBesselJ a x hx
  have hg := hasDerivAt_realBesselJ_succ a x ha hx
  have h := ((hasDerivAt_id x).mul ((hf.pow 2).add (hg.pow 2))).sub
    ((hf.mul hg).const_mul (2*a+1))
  convert h using 1
  · funext t
    dsimp [adjacentBesselEnergy]
    ring
  · dsimp
    field_simp [hx.ne']
    ring

private theorem pair_energy_lower (c x f g : ℝ) (hc : 0≤c) (hcx : c≤x) :
    x/2*(f^2+g^2)≤x*(f^2+g^2)-c*f*g := by
  have h1 := mul_nonneg hc (sq_nonneg (f-g))
  have h2 := mul_nonneg (sub_nonneg.mpr hcx) (add_nonneg (sq_nonneg f) (sq_nonneg g))
  nlinarith only [h1,h2]

theorem adjacentBesselEnergy_lower (a x : ℝ) (ha : 0<a) (hx : 2*a+1≤x) :
    x/2*((realBesselJ a x)^2+(realBesselJ (a+1) x)^2)≤adjacentBesselEnergy a x :=
  pair_energy_lower _ _ _ _ (by linarith) hx

private theorem pair_energy_derivative_le (c x f g : ℝ) (hc : 0≤c) (hx : 0<x)
    (hcx : c≤x) : c*f*g/x-c*(x*(f^2+g^2)-c*f*g)/x^2≤0 := by
  have hl := pair_energy_lower c x f g hc hcx
  have hp : x*f*g≤x*(f^2+g^2)-c*f*g := by
    have he := mul_nonneg hx.le (sq_nonneg (f-g))
    nlinarith only [hl,he]
  have hm := mul_nonneg hc (sub_nonneg.mpr hp)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hx)).mp
  rw [zero_mul]
  field_simp
  nlinarith only [hm]

@[expose] def adjacentBesselWeightedEnergy (a x : ℝ) : ℝ :=
  Real.exp ((2*a+1)/x)*adjacentBesselEnergy a x

theorem hasDerivAt_adjacentBesselWeightedEnergy (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (adjacentBesselWeightedEnergy a)
      (Real.exp ((2*a+1)/x)*((2*a+1)*realBesselJ a x*realBesselJ (a+1) x/x-
        (2*a+1)*adjacentBesselEnergy a x/x^2)) x := by
  have h := (((hasDerivAt_inv hx.ne').const_mul (2*a+1)).exp).mul
    (hasDerivAt_adjacentBesselEnergy a x ha hx)
  convert h using 1
  · rfl
  · field_simp
    ring

theorem adjacentBesselWeightedEnergy_antitoneOn (a R : ℝ) (ha : 0<a)
    (hR : 1≤R) (hcR : 2*a+1≤R) : AntitoneOn (adjacentBesselWeightedEnergy a) (Ici R) := by
  have hderiv (x : ℝ) (hx : R≤x) := hasDerivAt_adjacentBesselWeightedEnergy a x ha (by linarith only [hR,hx])
  apply antitoneOn_of_deriv_nonpos (convex_Ici R)
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hxR : R≤x := (interior_subset hx)
    exact (hderiv x hxR).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxR : R≤x := interior_subset hx
    rw [(hderiv x hxR).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    exact pair_energy_derivative_le (2*a+1) x (realBesselJ a x) (realBesselJ (a+1) x)
      (by linarith) (by linarith) (le_trans hcR hxR)

theorem exists_realBesselJ_sq_bound_infty (a : ℝ) (ha : 0<a) :
    ∃ R C : ℝ,1≤R ∧ 0≤C ∧ ∀ x : ℝ,R≤x → x*(realBesselJ a x)^2≤C := by
  let R := max 1 (2*a+1)
  have hR : 1≤R := le_max_left _ _
  have hcR : 2*a+1≤R := le_max_right _ _
  have hE (x : ℝ) (hx : R≤x) : 0≤adjacentBesselEnergy a x := by
    have hl := adjacentBesselEnergy_lower a x ha (le_trans hcR hx)
    exact le_trans (mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hl
  refine ⟨R,2*adjacentBesselWeightedEnergy a R,hR,?_,?_⟩
  · exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (hE R le_rfl))
  · intro x hx
    have hmono := adjacentBesselWeightedEnergy_antitoneOn a R ha hR hcR
    have hm : adjacentBesselWeightedEnergy a x≤adjacentBesselWeightedEnergy a R :=
      hmono (show R∈Ici R from le_rfl) hx hx
    have hw : adjacentBesselEnergy a x≤adjacentBesselWeightedEnergy a x := by
      have hexp : 1≤Real.exp ((2*a+1)/x) := Real.one_le_exp_iff.mpr (div_nonneg (by linarith) (by linarith))
      exact (le_mul_of_one_le_left (hE x hx) hexp)
    have hl := adjacentBesselEnergy_lower a x ha (le_trans hcR hx)
    have hp := mul_nonneg (show (0:ℝ)≤x by linarith) (sq_nonneg (realBesselJ (a+1) x))
    nlinarith only [hm,hw,hl,hp]

end CauchyMoments
end
