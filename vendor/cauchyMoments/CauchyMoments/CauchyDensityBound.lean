module
public import CauchyMoments.CauchyTopNormRatio
public import CauchyMoments.PseudoJacobiDerivative
public import CauchyMoments.RealMoment
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform control of the actual finite intensity by total variation. -/
public section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
namespace CauchyMoments

private theorem weighted_young (p q m : ℝ) (hm : 0<m) :
    |p*q| ≤ (m*p^2+q^2/m)/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [mul_add,mul_div_cancel₀ _ hm.ne']
  rcases le_total 0 (p*q) with h|h
  · rw [abs_of_nonneg h];nlinarith [sq_nonneg (m*p-q)]
  · rw [abs_of_nonpos h];nlinarith [sq_nonneg (m*p+q)]

/-- Integrating a globally integrable derivative bounds a function that vanishes
at infinity by its total variation. -/
theorem le_integral_abs_deriv_of_integrable {F D : ℝ→ℝ}
    (hd : ∀x,HasDerivAt F (D x) x) (hD : Integrable D) (hF : Integrable F) (x : ℝ) :
    F x ≤ ∫t,|D t| := by
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=x)
    (fun t _ => hd t) hD.integrableOn hF.integrableOn
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=x)
    (fun t _ => hd t) hD.integrableOn ht
  have ha : |F x| ≤ ∫t in Ioi x,|D t| := by
    have hn := norm_integral_le_integral_norm (f:=D) (μ:=volume.restrict (Ioi x))
    simpa only [hi,zero_sub,Real.norm_eq_abs,abs_neg] using hn
  exact (le_abs_self _).trans (ha.trans (setIntegral_le_integral hD.abs (Eventually.of_forall (fun _ => abs_nonneg _))))

/-- A constant independent of matrix size controlling the actual finite density. -/
@[expose] def cauchyDensityBoundConstant (s : ℝ) : ℝ :=
  s*(1+(1+2*s)/(4*s^2-1))

theorem cauchyDensityBoundConstant_pos (s : ℝ) (hs : 1/2<s) :
    0<cauchyDensityBoundConstant s := by
  have hden : 0<4*s^2-1 := by nlinarith
  unfold cauchyDensityBoundConstant
  positivity

/-- The bound is proved from the actual Christoffel-Darboux derivative and
adjacent squared norms, on the full source range s>1/2. -/
theorem weighted_cauchyDensity_le (s : ℝ) (N : ℕ) (hs : 1/2<s) (x : ℝ) :
    (1+x^2)*pseudoJacobiKernelDensity s (N+1) (by linarith) x ≤
      cauchyDensityBoundConstant s*((N+1:ℕ):ℝ) := by
  let M : ℝ := ((N+1:ℕ):ℝ)
  let A := s+M
  have hM : 0<M := by dsimp [M];positivity
  have hs0 : 0<s := by linarith
  have hpL : (N:ℝ)<A-1/2 := by dsimp [A,M];push_cast;linarith
  have hqL : ((N+1:ℕ):ℝ)<A-1/2 := by dsimp [A];linarith
  let p := pseudoJacobiPolynomial A N (by linarith)
  let q := pseudoJacobiPolynomial A (N+1) (by linarith)
  let h := pseudoJacobiNorm A N hpL
  let k := pseudoJacobiNorm A (N+1) hqL
  have hh : 0<h := pseudoJacobiNorm_pos _ _ _
  let P := fun t : ℝ => p.eval t^2*cauchyWeight A t
  let Q := fun t : ℝ => q.eval t^2*cauchyWeight A t
  have hP : Integrable P := by
    simpa only [P,p,eval_mul,pow_two] using integrable_pseudoJacobiSquare A N (by linarith) hpL
  have hQ : Integrable Q := by
    simpa only [Q,q,eval_mul,pow_two] using integrable_pseudoJacobiSquare A (N+1) (by linarith) hqL
  have iP : ∫t,P t=h := by simp only [P,h,pseudoJacobiNorm,cauchyPolynomialIntegral,eval_mul,pow_two,p]
  have iQ : ∫t,Q t=k := by simp only [Q,k,pseudoJacobiNorm,cauchyPolynomialIntegral,eval_mul,pow_two,q]
  let D := fun t : ℝ => -2*s*cauchyWeight A t*p.eval t*q.eval t/h
  have hD : Integrable D := by
    have hi := integrable_pseudoJacobi_mul A N (N+1) hpL hqL
    convert (hi.const_mul (-2*s)).div_const h using 1
    funext t;dsimp [D,p,q];ring
  have hF : Integrable (fun t : ℝ => (1+t^2)*pseudoJacobiKernelDensity s (N+1) hs0 t) := by
    simpa using integrable_pseudoJacobiRealKernelMomentIntegral_integrand s (N+1) hs0 0 (by norm_num) (by linarith)
  have hb (t : ℝ) : |D t|≤s/h*(M*P t+Q t/M) := by
    have hw := (cauchyWeight_pos A t).le
    have hy := mul_le_mul_of_nonneg_left (weighted_young (p.eval t) (q.eval t) M hM) hw
    have he : |D t|=(2*s/h)*(cauchyWeight A t*|p.eval t*q.eval t|) := by
      dsimp [D]
      simp only [abs_div,abs_mul,abs_of_pos hh,abs_of_pos hs0,abs_of_pos (cauchyWeight_pos A t)]
      norm_num
      ring
    rw [he]
    have := mul_le_mul_of_nonneg_left hy (by positivity : 0≤2*s/h)
    convert this using 1; dsimp [P,Q]; ring
  have hiB : Integrable (fun t => s/h*(M*P t+Q t/M)) :=
    ((hP.const_mul M).add (hQ.div_const M)).const_mul _
  have hbint : (∫t,|D t|)≤s/h*(M*h+k/M) := by
    calc
      _ ≤ ∫t,s/h*(M*P t+Q t/M) := integral_mono hD.abs hiB hb
      _ = _ := by rw [integral_const_mul,integral_add (hP.const_mul M) (hQ.div_const M),
        integral_const_mul,integral_div,iP,iQ]
  have hr : k/h=M*(M+2*s)/(4*s^2-1) := cauchy_topNorm_ratio s N hs
  have hend : s/h*(M*h+k/M)≤cauchyDensityBoundConstant s*M := by
    have hden : 0<4*s^2-1 := by nlinarith only [hs]
    have hM1 : 1≤M := by dsimp [M];norm_cast;omega
    have he : s/h*(M*h+k/M)=s*(M+(k/h)/M) := by field_simp
    rw [he,hr]
    dsimp [cauchyDensityBoundConstant]
    rw [mul_assoc s _ M]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    have hcancel : M*(M+2*s)/(4*s^2-1)/M=(M+2*s)/(4*s^2-1) := by field_simp
    rw [hcancel]
    apply (mul_le_mul_iff_right₀ hden).mp
    field_simp
    linear_combination 2*(mul_le_mul_of_nonneg_left hM1 hs0.le)
  exact (le_integral_abs_deriv_of_integrable
    (fun t => hasDerivAt_pseudoJacobiKernelDensity s N hs0 t) hD hF x).trans (hbint.trans hend)

/-- The size-scaled actual density has a uniform inverse-square bound. -/
theorem scaled_cauchyDensity_le_inv_sq (s : ℝ) (N : ℕ) (hs : 1/2<s)
    (x : ℝ) (hx : 0<x) :
    ((N+1:ℕ):ℝ)*pseudoJacobiKernelDensity s (N+1) (by linarith) (((N+1:ℕ):ℝ)*x) ≤
      cauchyDensityBoundConstant s/x^2 := by
  let M : ℝ := ((N+1:ℕ):ℝ)
  have hM : 0<M := by dsimp [M];positivity
  have hd := weighted_cauchyDensity_le s N hs (M*x)
  have hr := pseudoJacobiKernelDensity_nonneg s (N+1) (by linarith) (M*x)
  have hc := (cauchyDensityBoundConstant_pos s hs).le
  change (1+(M*x)^2)*pseudoJacobiKernelDensity s (N+1) _ (M*x)≤_ at hd
  change M*pseudoJacobiKernelDensity s (N+1) _ (M*x)≤_
  apply (le_div_iff₀ (sq_pos_of_pos hx)).2
  have hm := mul_le_mul_of_nonneg_left hd hM.le
  have hm2 : 0<M^2 := sq_pos_of_pos hM
  nlinarith

end CauchyMoments
end
