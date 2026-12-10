/- Actual Mellin identities for Cauchy-weighted polynomials. -/
module
public import CauchyMoments.PseudoJacobiDerivative
public import CauchyMoments.PseudoJacobiMoment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Mellin integration against the Cauchy weight

The literal real half-line integrals are evaluated term by term by the
quadratic beta integral. The Mellin-Stein identity follows from the Gamma
recurrence on each monomial. All integrability conditions are established
from the stated degree and real-exponent bounds; no asymptotic integration
by parts or unproved boundary hypothesis is used.

The finite-kernel application proves source equation (24) on its full real
moment strip. It concerns the actual finite-kernel integral; identification
with the ensemble expectation remains a separate theorem.
-/

public section
noncomputable section
open Polynomial MeasureTheory Set
namespace CauchyMoments

@[expose] def cauchyMellinIntegral (A t : ℝ) (p : ℝ[X]) : ℝ :=
  ∫ x : ℝ in Ioi 0, x^t*p.eval x*cauchyWeight A x

private theorem cauchyRpow_complex (A u x : ℝ) (hx : 0<x) :
    (x:ℂ)^(u:ℂ)*(1+(x:ℂ)^2)^(-(A:ℂ)) =
      Complex.ofReal (x^u*cauchyWeight A x) := by
  rw [←Complex.ofReal_cpow hx.le]
  unfold cauchyWeight
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity : (0:ℝ)≤1+x^2)]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]

theorem integrableOn_cauchyRpow (A u : ℝ) (hu : -1<u) (hAu : u<2*A-1) :
    IntegrableOn (fun x : ℝ => x^u*cauchyWeight A x) (Ioi 0) := by
  have ha : 0<(Complex.ofReal ((u+1)/2)).re := by norm_num; linarith
  have hb : 0<(Complex.ofReal A-Complex.ofReal ((u+1)/2)).re := by norm_num; linarith
  have hi := integrableOn_quadraticBeta (Complex.ofReal ((u+1)/2)) (Complex.ofReal A) ha hb
  have he : (2:ℂ)*Complex.ofReal ((u+1)/2)-1=(u:ℂ) := by push_cast; ring
  rw [he] at hi
  have hr := (hi.congr_fun (fun x hx => cauchyRpow_complex A u x hx) measurableSet_Ioi).re
  change IntegrableOn (fun x : ℝ => (Complex.ofReal (x^u*cauchyWeight A x)).re) (Ioi 0) at hr
  simpa only [Complex.ofReal_re] using hr

theorem integral_cauchyRpow (A u : ℝ) (hu : -1<u) (hAu : u<2*A-1) :
    (∫ x : ℝ in Ioi 0, x^u*cauchyWeight A x) =
      Real.Gamma ((u+1)/2)*Real.Gamma (A-(u+1)/2)/(2*Real.Gamma A) := by
  have ha : 0<(Complex.ofReal ((u+1)/2)).re := by norm_num; linarith
  have hb : 0<(Complex.ofReal A-Complex.ofReal ((u+1)/2)).re := by norm_num; linarith
  have hi := integral_quadraticBeta (Complex.ofReal ((u+1)/2)) (Complex.ofReal A) ha hb
  have he : (2:ℂ)*Complex.ofReal ((u+1)/2)-1=(u:ℂ) := by push_cast; ring
  rw [he] at hi
  have hc : (∫ x : ℝ in Ioi 0, (x:ℂ)^(u:ℂ)*(1+(x:ℂ)^2)^(-(A:ℂ))) =
      Complex.ofReal (∫ x : ℝ in Ioi 0, x^u*cauchyWeight A x) := by
    calc
      _ = ∫ x : ℝ in Ioi 0, Complex.ofReal (x^u*cauchyWeight A x) :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => cauchyRpow_complex A u x hx)
      _ = _ := integral_complex_ofReal
  rw [hc] at hi
  apply Complex.ofReal_injective
  rw [hi]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ←Complex.Gamma_ofReal, Complex.ofReal_sub]

private theorem cauchyRpow_recurrence (A u : ℝ) (hu : -1<u) (hAu : u+2<2*A-1) :
    (2*A-u-3)*(∫ x : ℝ in Ioi 0, x^(u+2)*cauchyWeight A x) =
      (u+1)*(∫ x : ℝ in Ioi 0, x^u*cauchyWeight A x) := by
  rw [integral_cauchyRpow A (u+2) (by linarith) hAu,
    integral_cauchyRpow A u hu (by linarith)]
  have ha : (u+1)/2 ≠ 0 := by linarith
  have hb : A-(u+1)/2-1 ≠ 0 := by linarith
  have hgb := Real.Gamma_add_one hb
  rw [show A-(u+1)/2-1+1=A-(u+1)/2 by ring] at hgb
  rw [show (u+2+1)/2=(u+1)/2+1 by ring, Real.Gamma_add_one ha,
    show A-((u+1)/2+1)=A-(u+1)/2-1 by ring, hgb]
  ring

private theorem cauchyMellin_weight_sum (A t : ℝ) (p : ℝ[X]) (x : ℝ) (hx : 0<x) :
    x^t*p.eval x*cauchyWeight A x =
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d*(x^(t+(d:ℝ))*cauchyWeight A x) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Real.rpow_add hx, Real.rpow_natCast]
  ring

theorem integrableOn_cauchyMellinPolynomial (A t : ℝ) (p : ℝ[X])
    (ht : -1<t) (hAt : t+(p.natDegree:ℝ)<2*A-1) :
    IntegrableOn (fun x : ℝ => x^t*p.eval x*cauchyWeight A x) (Ioi 0) := by
  have hi : IntegrableOn
      (fun x : ℝ => ∑ d ∈ Finset.range (p.natDegree+1),
        p.coeff d*(x^(t+(d:ℝ))*cauchyWeight A x)) (Ioi 0) := by
    apply integrable_finsetSum
    intro d hd
    apply Integrable.const_mul
    apply integrableOn_cauchyRpow
    · have hd0 : (0:ℝ)≤d := Nat.cast_nonneg d
      linarith
    · have hdle : (d:ℝ)≤p.natDegree := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      linarith
  exact hi.congr_fun (fun x hx => (cauchyMellin_weight_sum A t p x hx).symm) measurableSet_Ioi

theorem cauchyMellinIntegral_eq_sum (A t : ℝ) (p : ℝ[X])
    (ht : -1<t) (hAt : t+(p.natDegree:ℝ)<2*A-1) :
    cauchyMellinIntegral A t p =
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d*
        (∫ x : ℝ in Ioi 0, x^(t+(d:ℝ))*cauchyWeight A x) := by
  unfold cauchyMellinIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi (cauchyMellin_weight_sum A t p)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro d hd
    apply Integrable.const_mul
    apply integrableOn_cauchyRpow
    · have hd0 : (0:ℝ)≤d := Nat.cast_nonneg d
      linarith
    · have hdle : (d:ℝ)≤p.natDegree := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      linarith

theorem cauchyMellinIntegral_C_mul (A t c : ℝ) (p : ℝ[X]) :
    cauchyMellinIntegral A t (C c*p)=c*cauchyMellinIntegral A t p := by
  unfold cauchyMellinIntegral
  simp only [eval_mul, eval_C]
  simp_rw [show ∀ x : ℝ, x^t*(c*p.eval x)*cauchyWeight A x =
    c*(x^t*p.eval x*cauchyWeight A x) by intro x; ring]
  exact integral_const_mul _ _

theorem cauchyMellinIntegral_add (A t : ℝ) (p q : ℝ[X])
    (hp : IntegrableOn (fun x : ℝ => x^t*p.eval x*cauchyWeight A x) (Ioi 0))
    (hq : IntegrableOn (fun x : ℝ => x^t*q.eval x*cauchyWeight A x) (Ioi 0)) :
    cauchyMellinIntegral A t (p+q) = cauchyMellinIntegral A t p+cauchyMellinIntegral A t q := by
  unfold cauchyMellinIntegral
  simp only [eval_add, mul_add, add_mul]
  exact integral_add hp hq

theorem cauchyMellinIntegral_X_mul (A t : ℝ) (p : ℝ[X]) :
    cauchyMellinIntegral A t (X*p) = cauchyMellinIntegral A (t+1) p := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Real.rpow_add hx, Real.rpow_one, eval_mul, eval_X]
  ring

/-- The polynomial whose Mellin integral is zero by the real Gamma recurrence. -/
@[expose] def cauchyMellinSteinPolynomial (A t : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (t+1)*(1+X^2)*p+X*((1+X^2)*p.derivative-2*C (A-1)*X*p)

private theorem mellinStein_X_pow (A t : ℝ) (d : ℕ) :
    cauchyMellinSteinPolynomial A t (X^d) =
      C (t+(d:ℝ)+1)*X^d+C (t+(d:ℝ)+3-2*A)*X^(d+2) := by
  cases d with
  | zero =>
    simp only [cauchyMellinSteinPolynomial, pow_zero, derivative_one, mul_zero,
      zero_sub, Nat.cast_zero, add_zero]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
    ring
  | succ d =>
    simp only [cauchyMellinSteinPolynomial, derivative_X_pow, Nat.succ_sub_one,
      Nat.cast_succ, map_add, map_sub, map_mul, map_ofNat, map_one]
    simp only [pow_succ]
    ring

private theorem mellinStein_sum (A t : ℝ) (p : ℝ[X]) :
    cauchyMellinSteinPolynomial A t p =
      ∑ d ∈ Finset.range (p.natDegree+1),
        C (p.coeff d)*cauchyMellinSteinPolynomial A t (X^d) := by
  unfold cauchyMellinSteinPolynomial
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib,
    Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring

private theorem mellinStein_weight_sum (A t : ℝ) (p : ℝ[X]) (x : ℝ) (hx : 0<x) :
    x^t*(cauchyMellinSteinPolynomial A t p).eval x*cauchyWeight A x =
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d*
        ((t+(d:ℝ)+1)*(x^(t+(d:ℝ))*cauchyWeight A x)+
          (t+(d:ℝ)+3-2*A)*(x^(t+(d:ℝ)+2)*cauchyWeight A x)) := by
  rw [mellinStein_sum]
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mellinStein_X_pow]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  simp only [Real.rpow_add hx, Real.rpow_natCast, Real.rpow_two]
  rw [pow_add]
  ring

private theorem integrableOn_mellinStein_term (A t : ℝ) (d : ℕ)
    (ht : -1<t) (hAt : t+(d:ℝ)<2*A-3) :
    IntegrableOn (fun x : ℝ =>
      (t+(d:ℝ)+1)*(x^(t+(d:ℝ))*cauchyWeight A x)+
        (t+(d:ℝ)+3-2*A)*(x^(t+(d:ℝ)+2)*cauchyWeight A x)) (Ioi 0) := by
  have hd0 : (0:ℝ)≤d := Nat.cast_nonneg d
  exact ((integrableOn_cauchyRpow A (t+(d:ℝ)) (by linarith) (by linarith)).const_mul _).add
    ((integrableOn_cauchyRpow A (t+(d:ℝ)+2) (by linarith) (by linarith)).const_mul _)

theorem integrableOn_cauchyMellinStein (A t : ℝ) (p : ℝ[X])
    (ht : -1<t) (hAt : t+(p.natDegree:ℝ)<2*A-3) :
    IntegrableOn (fun x : ℝ =>
      x^t*(cauchyMellinSteinPolynomial A t p).eval x*cauchyWeight A x) (Ioi 0) := by
  have hi : IntegrableOn
      (fun x : ℝ => ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d*
        ((t+(d:ℝ)+1)*(x^(t+(d:ℝ))*cauchyWeight A x)+
          (t+(d:ℝ)+3-2*A)*(x^(t+(d:ℝ)+2)*cauchyWeight A x))) (Ioi 0) := by
    apply integrable_finsetSum
    intro d hd
    apply Integrable.const_mul
    apply integrableOn_mellinStein_term A t d ht
    have hdle : (d:ℝ)≤p.natDegree := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    linarith
  exact hi.congr_fun (fun x hx => (mellinStein_weight_sum A t p x hx).symm) measurableSet_Ioi

theorem cauchyMellinIntegral_stein (A t : ℝ) (p : ℝ[X])
    (ht : -1<t) (hAt : t+(p.natDegree:ℝ)<2*A-3) :
    cauchyMellinIntegral A t (cauchyMellinSteinPolynomial A t p)=0 := by
  unfold cauchyMellinIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi (mellinStein_weight_sum A t p)]
  have hterm (d : ℕ) (hd : d ∈ Finset.range (p.natDegree+1)) :
      t+(d:ℝ)<2*A-3 := by
    have hdle : (d:ℝ)≤p.natDegree := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    linarith
  rw [integral_finsetSum _ (fun d hd => (integrableOn_mellinStein_term A t d ht (hterm d hd)).const_mul _)]
  apply Finset.sum_eq_zero
  intro d hd
  rw [integral_const_mul]
  have hd0 : (0:ℝ)≤d := Nat.cast_nonneg d
  have h0 := integrableOn_cauchyRpow A (t+(d:ℝ)) (by linarith) (by linarith [hterm d hd])
  have h2 := integrableOn_cauchyRpow A (t+(d:ℝ)+2) (by linarith) (by linarith [hterm d hd])
  rw [integral_add (h0.const_mul _) (h2.const_mul _)]
  simp only [integral_const_mul]
  have hm := cauchyRpow_recurrence A (t+(d:ℝ)) (by linarith) (by linarith [hterm d hd])
  have hz : (t+(d:ℝ)+1)*(∫ x : ℝ in Ioi 0, x^(t+(d:ℝ))*cauchyWeight A x)+
      (t+(d:ℝ)+3-2*A)*(∫ x : ℝ in Ioi 0, x^(t+(d:ℝ)+2)*cauchyWeight A x)=0 := by
    linarith
  rw [hz, mul_zero]

theorem cauchyMellinIntegral_sub (A t : ℝ) (p q : ℝ[X])
    (hp : IntegrableOn (fun x : ℝ => x^t*p.eval x*cauchyWeight A x) (Ioi 0))
    (hq : IntegrableOn (fun x : ℝ => x^t*q.eval x*cauchyWeight A x) (Ioi 0)) :
    cauchyMellinIntegral A t (p-q) = cauchyMellinIntegral A t p-cauchyMellinIntegral A t q := by
  unfold cauchyMellinIntegral
  simp only [eval_sub, mul_sub, sub_mul]
  exact integral_sub hp hq

theorem cauchyMellinIntegral_X_pow_mul (A t : ℝ) (d : ℕ) (p : ℝ[X]) :
    cauchyMellinIntegral A t (X^d*p) = cauchyMellinIntegral A (t+(d:ℝ)) p := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Real.rpow_add hx, Real.rpow_natCast, eval_mul, eval_pow, eval_X]
  ring

private theorem mellin_integrable_C_mul (A t c : ℝ) (p : ℝ[X])
    (hp : IntegrableOn (fun x : ℝ => x^t*p.eval x*cauchyWeight A x) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => x^t*(C c*p).eval x*cauchyWeight A x) (Ioi 0) := by
  have hc : IntegrableOn (fun x : ℝ => c*(x^t*p.eval x*cauchyWeight A x)) (Ioi 0) :=
    hp.const_mul c
  exact hc.congr_fun (fun x _ => by simp only [eval_mul,eval_C]; ring) measurableSet_Ioi

/-- The Mellin integration-by-parts identity, proved by finite Gamma recurrence.
The exponent and degree bounds imply all three integrals converge. -/
theorem cauchyMellinIntegral_sigma_derivative (A t : ℝ) (p : ℝ[X])
    (ht : 0<t) (hAt : t+(p.natDegree:ℝ)<2*A-2) :
    cauchyMellinIntegral A t ((1+X^2)*p.derivative) =
      (2*A-t-2)*cauchyMellinIntegral A (t+1) p-t*cauchyMellinIntegral A (t-1) p := by
  let u := t-1
  let S := cauchyMellinSteinPolynomial A u p
  let D := X*((1+X^2)*p.derivative)
  let R := C t*p+C (t+2-2*A)*(X^2*p)
  have hu : -1<u := by dsimp [u]; linarith
  have hcap : u+(p.natDegree:ℝ)<2*A-3 := by dsimp [u]; linarith
  have hp := integrableOn_cauchyMellinPolynomial A u p hu (by linarith)
  have hpx : IntegrableOn (fun x : ℝ => x^u*(X^2*p).eval x*cauchyWeight A x) (Ioi 0) := by
    apply integrableOn_cauchyMellinPolynomial A u (X^2*p) hu
    have hd : ((X^2*p : ℝ[X]).natDegree:ℝ)≤2+(p.natDegree:ℝ) := by
      have hd0 : (X^2*p : ℝ[X]).natDegree≤2+p.natDegree := by
        exact natDegree_mul_le.trans (by rw [natDegree_X_pow])
      exact_mod_cast hd0
    linarith
  have hRt := mellin_integrable_C_mul A u t p hp
  have hRx := mellin_integrable_C_mul A u (t+2-2*A) (X^2*p) hpx
  have hR : IntegrableOn (fun x : ℝ => x^u*R.eval x*cauchyWeight A x) (Ioi 0) := by
    dsimp only [R]
    simp only [eval_add,mul_add,add_mul]
    exact hRt.add hRx
  have hS := integrableOn_cauchyMellinStein A u p hu hcap
  have he : D=S-R := by dsimp only [D,S,R,cauchyMellinSteinPolynomial,u];
                                      simp only [map_add,map_sub,map_mul,map_ofNat,map_one]; ring
  have hzero := cauchyMellinIntegral_stein A u p hu hcap
  have hDI : cauchyMellinIntegral A u D =
      -(t*cauchyMellinIntegral A u p+(t+2-2*A)*cauchyMellinIntegral A (u+2) p) := by
    rw [he,cauchyMellinIntegral_sub A u S R hS hR,hzero,zero_sub]
    congr 1
    rw [cauchyMellinIntegral_add A u _ _ hRt hRx,
      cauchyMellinIntegral_C_mul,cauchyMellinIntegral_C_mul,cauchyMellinIntegral_X_pow_mul]
    norm_num
  have hshift : cauchyMellinIntegral A u D =
      cauchyMellinIntegral A t ((1+X^2)*p.derivative) := by
    rw [show D=X*((1+X^2)*p.derivative) from rfl,cauchyMellinIntegral_X_mul]
    rw [show u+1=t by dsimp [u]; ring]
  rw [hshift] at hDI
  rw [show u+2=t+1 by dsimp [u]; ring] at hDI
  dsimp only [u] at hDI
  rw [hDI]
  ring

theorem integrableOn_cauchyMellin_sigma_derivative (A t : ℝ) (p : ℝ[X])
    (ht : 0<t) (hAt : t+(p.natDegree:ℝ)<2*A-2) :
    IntegrableOn (fun x : ℝ =>
      x^t*((1+X^2)*p.derivative).eval x*cauchyWeight A x) (Ioi 0) := by
  by_cases hp : p.natDegree=0
  · rw [derivative_of_natDegree_zero hp]
    simpa only [mul_zero,eval_zero,zero_mul] using
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi 0))
  apply integrableOn_cauchyMellinPolynomial A t _ (by linarith)
  have hd0 : ((1+X^2)*p.derivative : ℝ[X]).natDegree≤
      (1+(X:ℝ[X])^2).natDegree+p.derivative.natDegree := natDegree_mul_le
  have hsig : (1+(X:ℝ[X])^2).natDegree=2 := by simp
  rw [hsig] at hd0
  have hder := natDegree_derivative_le p
  have hd : ((1+X^2)*p.derivative : ℝ[X]).natDegree≤p.natDegree+1 := by omega
  have hc : (((1+X^2)*p.derivative : ℝ[X]).natDegree:ℝ)≤(p.natDegree:ℝ)+1 := by exact_mod_cast hd
  linarith

/-- Integrating a first-order pseudo-Jacobi shift transfers differentiation to
its Mellin exponent. All convergence conditions follow from this degree cap. -/
theorem cauchyMellinIntegral_pseudoJacobiShift (A t d : ℝ) (p : ℝ[X])
    (ht : 0<t) (hAt : t+(p.natDegree:ℝ)<2*A-2) :
    cauchyMellinIntegral A t (pseudoJacobiShift d p) =
      (2*A-t-2+d)*cauchyMellinIntegral A (t+1) p-t*cauchyMellinIntegral A (t-1) p := by
  have hX : IntegrableOn (fun x : ℝ => x^t*(X*p).eval x*cauchyWeight A x) (Ioi 0) := by
    apply integrableOn_cauchyMellinPolynomial A t _ (by linarith)
    have hd0 : (X*p : ℝ[X]).natDegree≤1+p.natDegree :=
      natDegree_mul_le.trans (by rw [natDegree_X])
    have hc : ((X*p : ℝ[X]).natDegree:ℝ)≤1+(p.natDegree:ℝ) := by exact_mod_cast hd0
    linarith
  have hC := mellin_integrable_C_mul A t d (X*p) hX
  unfold pseudoJacobiShift
  rw [show (C d*X*p : ℝ[X])=C d*(X*p) by ring]
  rw [cauchyMellinIntegral_add A t _ _
      (integrableOn_cauchyMellin_sigma_derivative A t p ht hAt) hC,
    cauchyMellinIntegral_sigma_derivative A t p ht hAt,
    cauchyMellinIntegral_C_mul,cauchyMellinIntegral_X_mul]
  ring

theorem cauchyMellinIntegral_weighted_derivative (A t : ℝ) (p : ℝ[X])
    (ht : 0<t) (hAt : t+(p.natDegree:ℝ)<2*A-2) :
    cauchyMellinIntegral A t (pseudoJacobiShift (-2*A) p) =
      -t*cauchyMellinIntegral A (t-1) p-(t+2)*cauchyMellinIntegral A (t+1) p := by
  rw [cauchyMellinIntegral_pseudoJacobiShift A t (-2*A) p ht hAt]
  ring

/-- A polynomial Stein equation transfers to actual convergent Mellin integrals.
Only the input polynomial needs a degree cap; the scaled right-hand side
inherits integrability from the polynomial identity. -/
theorem cauchyMellinIntegral_of_stein_eq (A t c : ℝ) (p q : ℝ[X])
    (ht : -1<t) (hAt : t+(p.natDegree:ℝ)<2*A-3)
    (heq : (1+X^2)*p.derivative-2*C (A-1)*X*p=C c*q) :
    (t+1)*cauchyMellinIntegral A t ((1+X^2)*p)+
      c*cauchyMellinIntegral A (t+1) q=0 := by
  let R := (1+X^2)*p
  let S := cauchyMellinSteinPolynomial A t p
  have hR : IntegrableOn (fun x : ℝ => x^t*R.eval x*cauchyWeight A x) (Ioi 0) := by
    apply integrableOn_cauchyMellinPolynomial A t R ht
    have hd0 : R.natDegree≤2+p.natDegree :=
      natDegree_mul_le.trans (by rw [natDegree_one_add,natDegree_X_pow])
    have hd : (R.natDegree:ℝ)≤2+(p.natDegree:ℝ) := by exact_mod_cast hd0
    linarith
  have hRc := mellin_integrable_C_mul A t (t+1) R hR
  have hS := integrableOn_cauchyMellinStein A t p ht hAt
  have hzero := cauchyMellinIntegral_stein A t p ht hAt
  have hid : C c*(X*q)=S-C (t+1)*R := by
    dsimp only [S,R,cauchyMellinSteinPolynomial]
    rw [heq]
    ring
  have hM : c*cauchyMellinIntegral A (t+1) q =
      -(t+1)*cauchyMellinIntegral A t R := by
    rw [←cauchyMellinIntegral_X_mul,←cauchyMellinIntegral_C_mul,hid,
      cauchyMellinIntegral_sub A t S (C (t+1)*R) hS hRc,hzero,
      cauchyMellinIntegral_C_mul]
    ring
  change (t+1)*cauchyMellinIntegral A t R+_=0
  rw [hM]
  ring

/-- Mellin form of the weighted pseudo-Jacobi Wronskian identity. -/
theorem pseudoJacobiWronskianMellin_identity (s t : ℝ) (n : ℕ)
    (hs : 0<s) (ht : -2<t) (hst : t<2*s-2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    (t+2)*cauchyMellinIntegral A (t+1) ((1+X^2)*diagonalWronskian p q) =
      2*s*cauchyMellinIntegral A (t+2) (p*q) := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  let W := diagonalWronskian p q
  have heq : (1+X^2)*W.derivative-2*C (A-1)*X*W=C (-2*s)*(p*q) := by
    have he := pseudoJacobiWronskian_stein A n hn hn1
    change (1+X^2)*W.derivative-2*C (A-1)*X*W=C (2*((n:ℝ)+1-A))*p*q at he
    rw [he]
    have hc : 2*((n:ℝ)+1-A) = -2*s := by dsimp [A]; push_cast; ring
    rw [hc]
    ring
  have hd : W.natDegree≤2*n := by
    have he : W=p*q.derivative-p.derivative*q := by dsimp only [W,diagonalWronskian]; ring
    rw [he]
    apply (natDegree_polynomial_wronskian_le p q).trans
    simp only [p,q,natDegree_pseudoJacobiPolynomial]
    omega
  have hcap : (t+1)+(W.natDegree:ℝ)<2*A-3 := by
    have hd' : (W.natDegree:ℝ)≤2*(n:ℝ) := by exact_mod_cast hd
    dsimp [A]
    push_cast
    linarith
  have hM := cauchyMellinIntegral_of_stein_eq A (t+1) (-2*s) W (p*q) (by linarith) hcap heq
  rw [show t+1+1=t+2 by ring] at hM
  change (t+2)*cauchyMellinIntegral A (t+1) ((1+X^2)*W)=2*s*cauchyMellinIntegral A (t+2) (p*q)
  linarith

theorem pseudoJacobiWronskianMellin_eq (s t : ℝ) (n : ℕ)
    (hs : 0<s) (ht : -2<t) (hst : t<2*s-2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    cauchyMellinIntegral A (t+1) ((1+X^2)*diagonalWronskian p q) =
      (2*s/(t+2))*cauchyMellinIntegral A (t+2) (p*q) := by
  dsimp only
  have hM := pseudoJacobiWronskianMellin_identity s t n hs ht hst
  dsimp only at hM
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by linarith : t+2≠0)).mpr
  rw [mul_comm]
  exact hM

theorem pseudoJacobiKernelPolynomial_stein (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let h := pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith)
    (1+X^2)*(pseudoJacobiKernelPolynomial s (n+1) hs).derivative-
      2*C (A-1)*X*pseudoJacobiKernelPolynomial s (n+1) hs =
        C (-2*s/h)*(p*q) := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  have hL2 : (n:ℝ)<A-1/2 := by dsimp [A]; push_cast; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  let h := pseudoJacobiNorm A n hL2
  change _ = C (-2*s/h)*(p*q)
  have hCD : pseudoJacobiKernelPolynomial s (n+1) hs = C (h⁻¹)*diagonalWronskian p q :=
    pseudoJacobiKernelPolynomial_christoffelDarboux s n hs
  rw [hCD, derivative_C_mul]
  calc
    _ = C (h⁻¹)*((1+X^2)*(diagonalWronskian p q).derivative-
        2*C (A-1)*X*diagonalWronskian p q) := by ring
    _ = C (h⁻¹)*(C (2*((n:ℝ)+1-A))*p*q) := by
      rw [pseudoJacobiWronskian_stein]
    _ = _ := by
      simp only [←mul_assoc]
      rw [←map_mul]
      have he : h⁻¹*(2*((n:ℝ)+1-A)) = -2*s/h := by
        dsimp [A]
        push_cast
        ring
      rw [he]

theorem integrableOn_pseudoJacobiProductMellin (s k : ℝ) (n : ℕ)
    (hs : 0<s) (hk : -1/2<k) (hsk : k<s-1/2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    IntegrableOn (fun x : ℝ => x^(2*k+1)*(p*q).eval x*cauchyWeight A x) (Ioi 0) := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  change IntegrableOn (fun x : ℝ => x^(2*k+1)*(p*q).eval x*cauchyWeight A x) (Ioi 0)
  apply integrableOn_cauchyMellinPolynomial
  · linarith
  · have hd0 : (p*q).natDegree ≤ n+(n+1) := by
      exact natDegree_mul_le.trans (by simp only [p,q,natDegree_pseudoJacobiPolynomial]; rfl)
    have hd : ((p*q).natDegree:ℝ) ≤ (n:ℝ)+((n+1:ℕ):ℝ) := by exact_mod_cast hd0
    dsimp [A]
    push_cast at hd ⊢
    linarith

theorem halfLine_pseudoJacobiKernelMoment_eq_product (s k : ℝ) (n : ℕ)
    (hs : 0<s) (hk : -1/2<k) (hsk : k<s-1/2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let h := pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith)
    (∫ x : ℝ in Ioi 0, x^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s (n+1) hs x)) =
      (2*s/h/(2*k+1))*cauchyMellinIntegral A (2*k+1) (p*q) := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  have hL2 : (n:ℝ)<A-1/2 := by dsimp [A]; push_cast; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  let h := pseudoJacobiNorm A n hL2
  let K := pseudoJacobiKernelPolynomial s (n+1) hs
  let R := (1+X^2)*K
  let T := X*(p*q)
  have ht : -1<2*k := by linarith
  have hdegK : 2*k+(K.natDegree:ℝ)<2*A-3 := by
    have hd := natDegree_pseudoJacobiKernelPolynomial s (n+1) hs (by omega)
    have he : K.natDegree=2*n := by simpa only [K,Nat.add_sub_cancel] using hd
    rw [he]
    dsimp [A]
    push_cast
    linarith
  have hR : IntegrableOn (fun x : ℝ => x^(2*k)*R.eval x*cauchyWeight A x) (Ioi 0) := by
    apply integrableOn_cauchyMellinPolynomial A (2*k) R ht
    have hd := natDegree_pseudoJacobiMomentPolynomial s (n+1) hs (by omega)
    change (pseudoJacobiMomentPolynomial s (n+1) hs).natDegree=2*(n+1) at hd
    change 2*k+((pseudoJacobiMomentPolynomial s (n+1) hs).natDegree:ℝ)<2*A-1
    rw [hd]
    dsimp [A]
    push_cast
    linarith
  have hT : IntegrableOn (fun x : ℝ => x^(2*k)*T.eval x*cauchyWeight A x) (Ioi 0) := by
    have hi := integrableOn_pseudoJacobiProductMellin s k n hs hk hsk
    exact hi.congr_fun (fun x hx => by
      dsimp only [T,p,q,A]
      simp only [eval_mul,eval_X,Real.rpow_add hx,Real.rpow_one]
      ring) measurableSet_Ioi
  have hpoly : cauchyMellinSteinPolynomial A (2*k) K =
      C (2*k+1)*R+C (-2*s/h)*T := by
    unfold cauchyMellinSteinPolynomial
    have hS := pseudoJacobiKernelPolynomial_stein s n hs
    change (1+X^2)*K.derivative-2*C (A-1)*X*K=C (-2*s/h)*(p*q) at hS
    rw [hS]
    dsimp only [R,T]
    ring
  have hRc : IntegrableOn (fun x : ℝ => x^(2*k)*(C (2*k+1)*R).eval x*cauchyWeight A x) (Ioi 0) := by
    have hc : IntegrableOn (fun x : ℝ => (2*k+1)*(x^(2*k)*R.eval x*cauchyWeight A x)) (Ioi 0) :=
      hR.const_mul (2*k+1)
    exact hc.congr_fun (fun x _ => by simp only [eval_mul,eval_C]; ring) measurableSet_Ioi
  have hTc : IntegrableOn (fun x : ℝ => x^(2*k)*(C (-2*s/h)*T).eval x*cauchyWeight A x) (Ioi 0) := by
    have hc : IntegrableOn (fun x : ℝ => (-2*s/h)*(x^(2*k)*T.eval x*cauchyWeight A x)) (Ioi 0) :=
      hT.const_mul (-2*s/h)
    exact hc.congr_fun (fun x _ => by simp only [eval_mul,eval_C]; ring) measurableSet_Ioi
  have hzero := cauchyMellinIntegral_stein A (2*k) K ht hdegK
  rw [hpoly,cauchyMellinIntegral_add A (2*k) _ _ hRc hTc,
    cauchyMellinIntegral_C_mul,cauchyMellinIntegral_C_mul] at hzero
  have hX : cauchyMellinIntegral A (2*k) T=cauchyMellinIntegral A (2*k+1) (p*q) :=
    cauchyMellinIntegral_X_mul A (2*k) (p*q)
  rw [hX] at hzero
  change _ = (2*s/h/(2*k+1))*cauchyMellinIntegral A (2*k+1) (p*q)
  have hleft : (∫ x : ℝ in Ioi 0, x^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s (n+1) hs x)) =
      cauchyMellinIntegral A (2*k) R := by
    unfold cauchyMellinIntegral
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [R,K]
    simp only [eval_mul,eval_add,eval_one,eval_pow,eval_X,pseudoJacobiKernelDensity]
    ring
  rw [hleft]
  have he : (2*s/h/(2*k+1))*cauchyMellinIntegral A (2*k+1) (p*q) =
      ((2*s/h)*cauchyMellinIntegral A (2*k+1) (p*q))/(2*k+1) := by ring
  rw [he]
  apply (eq_div_iff (by linarith : 2*k+1≠0)).mpr
  rw [mul_comm (cauchyMellinIntegral A (2*k) R) (2*k+1)]
  apply sub_eq_zero.mp
  convert hzero using 1; ring

theorem integrable_real_pseudoJacobiKernelMoment (s k : ℝ) (N : ℕ)
    (hs : 0<s) (hk : -1/2<k) (hsk : k<s-1/2) :
    Integrable (fun x : ℝ => |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) := by
  have hi := integrable_pseudoJacobiKernelMoment s N hs (k:ℂ) (by simpa using hk) (by simpa using hsk)
  have he (x : ℝ) : pseudoJacobiKernelMomentIntegrand s N hs (k:ℂ) x =
      Complex.ofReal (|x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) := by
    unfold pseudoJacobiKernelMomentIntegrand
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow (abs_nonneg x),Complex.ofReal_ofNat]
  have hc : Integrable (fun x : ℝ =>
      Complex.ofReal (|x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x))) :=
    hi.congr (Filter.Eventually.of_forall he)
  have hr := hc.re
  change Integrable (fun x : ℝ =>
    (Complex.ofReal (|x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x))).re) at hr
  simpa only [Complex.ofReal_re] using hr

theorem real_pseudoJacobiKernelMoment_eq_twice (s k : ℝ) (N : ℕ) (hs : 0<s) :
    (∫ x : ℝ, |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) =
      2*(∫ x : ℝ in Ioi 0, x^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x)) := by
  have hD (x : ℝ) : pseudoJacobiKernelDensity s N hs |x|=pseudoJacobiKernelDensity s N hs x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,pseudoJacobiKernelDensity_neg]
  have he (x : ℝ) :
      |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x) =
        |x|^(2*k)*((1+|x|^2)*pseudoJacobiKernelDensity s N hs |x|) := by
    rw [hD, sq_abs]
  simp_rw [he]
  exact integral_comp_abs (f:=fun x : ℝ =>
    x^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s N hs x))

/-- Source equation (24) for the actual finite-kernel moment, for `N=n+1`.
All half-line and whole-line integrability assertions follow on the full
stated real moment strip. Ensemble identification is a separate theorem. -/
theorem pseudoJacobiKernelMoment_eq24 (s k : ℝ) (n : ℕ)
    (hs : 0<s) (hk : -1/2<k) (hsk : k<s-1/2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let h := pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith)
    (∫ x : ℝ, |x|^(2*k)*((1+x^2)*pseudoJacobiKernelDensity s (n+1) hs x)) =
      (4*s/h/(2*k+1))*
        (∫ x : ℝ in Ioi 0, x^(2*k+1)*p.eval x*q.eval x*cauchyWeight A x) := by
  dsimp only
  rw [real_pseudoJacobiKernelMoment_eq_twice,
    halfLine_pseudoJacobiKernelMoment_eq_product s k n hs hk hsk]
  unfold cauchyMellinIntegral
  simp only [eval_mul]
  simp_rw [←mul_assoc]
  ring

end CauchyMoments
end
