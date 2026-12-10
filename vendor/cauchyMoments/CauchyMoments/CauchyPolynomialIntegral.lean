/- Actual real Cauchy polynomial integrals underlying pseudo-Jacobi orthogonality. -/
module
public import CauchyMoments.QuadraticBeta
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp

/-!
# Real Cauchy polynomial integrals and the Stein identity

The weight and polynomial functional are literal real Lebesgue integrals.
Integrability is established from the positive half-line quadratic beta integral
and reflection. Gamma recurrence proves the Stein identity on monomials, and
finite polynomial expansion proves it for every degree-admissible polynomial.
This module makes no assertion about the random-matrix ensemble density.
-/

public section
noncomputable section
open Polynomial MeasureTheory Set
namespace CauchyMoments

@[expose] def cauchyWeight (A x : ℝ) : ℝ := (1+x^2)^(-A)
@[expose] def cauchyPolynomialIntegral (A : ℝ) (p : ℝ[X]) : ℝ :=
  ∫ x : ℝ, p.eval x * cauchyWeight A x

theorem cauchyWeight_neg (A x : ℝ) : cauchyWeight A (-x) = cauchyWeight A x := by
  simp only [cauchyWeight, neg_sq]

theorem cauchyWeight_pos (A x : ℝ) : 0 < cauchyWeight A x :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem monomial_complex_eq (A : ℝ) (d : ℕ) (x : ℝ) :
    (x:ℂ)^(d:ℂ)*(1+(x:ℂ)^2)^(-(A:ℂ)) = ((x^d*cauchyWeight A x : ℝ):ℂ) := by
  rw [Complex.cpow_natCast]
  simp only [cauchyWeight, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  rw [Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ 1+x^2),
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]

private theorem monomial_half_integrable (A : ℝ) (d : ℕ)
    (hd : (d:ℝ) < 2*A-1) :
    IntegrableOn (fun x : ℝ => x^d*cauchyWeight A x) (Ioi 0) := by
  have ha : 0 < (((((d:ℝ)+1)/2):ℝ):ℂ).re := by norm_num; positivity
  have hb : 0 < ((A:ℂ)-((((d:ℝ)+1)/2):ℝ)).re := by
    norm_num
    linarith
  have h := integrableOn_quadraticBeta (Complex.ofReal (((d:ℝ)+1)/2)) (Complex.ofReal A) ha hb
  have he : (2:ℂ)*((((d:ℝ)+1)/2):ℝ)-1 = (d:ℂ) := by push_cast; ring
  rw [he] at h
  have h' : IntegrableOn (fun x : ℝ => ((x^d*cauchyWeight A x : ℝ):ℂ)) (Ioi 0) :=
    h.congr_fun (fun x _ => monomial_complex_eq A d x) measurableSet_Ioi
  have hr := h'.re
  change IntegrableOn (fun x : ℝ => (Complex.ofReal (x^d*cauchyWeight A x)).re) (Ioi 0) at hr
  simpa only [Complex.ofReal_re] using hr

private theorem monomial_half_integral (A : ℝ) (d : ℕ)
    (hd : (d:ℝ) < 2*A-1) :
    (∫ x : ℝ in Ioi 0, x^d*cauchyWeight A x) =
      Real.Gamma (((d:ℝ)+1)/2) * Real.Gamma (A-((d:ℝ)+1)/2) / (2*Real.Gamma A) := by
  have ha : 0 < (((((d:ℝ)+1)/2):ℝ):ℂ).re := by norm_num; positivity
  have hb : 0 < ((A:ℂ)-((((d:ℝ)+1)/2):ℝ)).re := by norm_num; linarith
  have h := integral_quadraticBeta (Complex.ofReal (((d:ℝ)+1)/2)) (Complex.ofReal A) ha hb
  have he : (2:ℂ)*((((d:ℝ)+1)/2):ℝ)-1 = (d:ℂ) := by push_cast; ring
  rw [he] at h
  have hi : (∫ x : ℝ in Ioi 0, (x:ℂ)^(d:ℂ)*(1+(x:ℂ)^2)^(-(A:ℂ))) =
      Complex.ofReal (∫ x : ℝ in Ioi 0, x^d*cauchyWeight A x) := by
    calc
      _ = ∫ x : ℝ in Ioi 0, Complex.ofReal (x^d*cauchyWeight A x) :=
        integral_congr_ae (Filter.Eventually.of_forall (monomial_complex_eq A d))
      _ = _ := integral_complex_ofReal
  rw [hi] at h
  apply Complex.ofReal_injective
  rw [h]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← Complex.Gamma_ofReal, Complex.ofReal_sub]

private theorem monomial_neg (A : ℝ) (d : ℕ) (x : ℝ) :
    (-x)^d*cauchyWeight A (-x) = (-1:ℝ)^d*(x^d*cauchyWeight A x) := by
  rw [cauchyWeight_neg, neg_pow]
  ring

private theorem monomial_left_integrable (A : ℝ) (d : ℕ)
    (hd : (d:ℝ) < 2*A-1) :
    IntegrableOn (fun x : ℝ => x^d*cauchyWeight A x) (Iic 0) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  rw [e.integrableOn_map_iff]
  simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  have hi : IntegrableOn (fun x : ℝ => (-1:ℝ)^d * (x^d*cauchyWeight A x)) (Ioi 0) :=
    (monomial_half_integrable A d hd).const_mul ((-1:ℝ)^d)
  exact hi.congr_fun (fun x _ => (monomial_neg A d x).symm) measurableSet_Ioi

theorem integrable_cauchyMonomial (A : ℝ) (d : ℕ) (hd : (d:ℝ) < 2*A-1) :
    Integrable (fun x : ℝ => x^d*cauchyWeight A x) := by
  have h := (monomial_left_integrable A d hd).union (monomial_half_integrable A d hd)
  simpa only [Iic_union_Ioi, integrableOn_univ] using h

theorem integral_cauchyMonomial (A : ℝ) (d : ℕ) (hd : (d:ℝ) < 2*A-1) :
    (∫ x : ℝ, x^d*cauchyWeight A x) =
      (1+(-1:ℝ)^d) * (Real.Gamma (((d:ℝ)+1)/2) *
        Real.Gamma (A-((d:ℝ)+1)/2) / (2*Real.Gamma A)) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (monomial_left_integrable A d hd) (monomial_half_integrable A d hd)]
  have hleft : (∫ x : ℝ in Iic 0, x^d*cauchyWeight A x) =
      (-1:ℝ)^d * ∫ x : ℝ in Ioi 0, x^d*cauchyWeight A x := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    simp_rw [monomial_neg]
    exact integral_const_mul _ _
  rw [hleft, monomial_half_integral A d hd]
  ring

theorem integrable_cauchyWeight (A : ℝ) (hA : 1/2 < A) :
    Integrable (cauchyWeight A) := by
  have hi := integrable_cauchyMonomial A 0 (by norm_num; linarith)
  simpa only [pow_zero, one_mul] using hi

private theorem polynomial_weight_sum (A : ℝ) (p : ℝ[X]) (x : ℝ) :
    p.eval x * cauchyWeight A x =
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d * (x^d*cauchyWeight A x) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp [Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]

theorem integrable_cauchyPolynomial (A : ℝ) (p : ℝ[X])
    (hd : (p.natDegree:ℝ) < 2*A-1) :
    Integrable (fun x : ℝ => p.eval x*cauchyWeight A x) := by
  simp_rw [polynomial_weight_sum]
  apply integrable_finsetSum
  intro d hmem
  apply Integrable.const_mul
  apply integrable_cauchyMonomial
  exact lt_of_le_of_lt (by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hmem))) hd

theorem cauchyPolynomialIntegral_eq_sum (A : ℝ) (p : ℝ[X])
    (hd : (p.natDegree:ℝ) < 2*A-1) :
    cauchyPolynomialIntegral A p =
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d *
        (∫ x : ℝ, x^d*cauchyWeight A x) := by
  unfold cauchyPolynomialIntegral
  simp_rw [polynomial_weight_sum]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro d hmem
    apply Integrable.const_mul
    apply integrable_cauchyMonomial
    exact lt_of_le_of_lt (by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hmem))) hd

theorem cauchyPolynomialIntegral_zero (A : ℝ) : cauchyPolynomialIntegral A 0 = 0 := by
  simp [cauchyPolynomialIntegral]

theorem cauchyPolynomialIntegral_add (A : ℝ) (p q : ℝ[X])
    (hp : Integrable (fun x : ℝ => p.eval x*cauchyWeight A x))
    (hq : Integrable (fun x : ℝ => q.eval x*cauchyWeight A x)) :
    cauchyPolynomialIntegral A (p+q) =
      cauchyPolynomialIntegral A p+cauchyPolynomialIntegral A q := by
  simp only [cauchyPolynomialIntegral, eval_add, add_mul]
  exact integral_add hp hq

theorem cauchyPolynomialIntegral_sub (A : ℝ) (p q : ℝ[X])
    (hp : Integrable (fun x : ℝ => p.eval x*cauchyWeight A x))
    (hq : Integrable (fun x : ℝ => q.eval x*cauchyWeight A x)) :
    cauchyPolynomialIntegral A (p-q) =
      cauchyPolynomialIntegral A p-cauchyPolynomialIntegral A q := by
  simp only [cauchyPolynomialIntegral, eval_sub, sub_mul]
  exact integral_sub hp hq

theorem cauchyPolynomialIntegral_C_mul (A c : ℝ) (p : ℝ[X]) :
    cauchyPolynomialIntegral A (C c*p) = c*cauchyPolynomialIntegral A p := by
  simp [cauchyPolynomialIntegral, mul_assoc, integral_const_mul]

theorem integral_cauchyMonomial_odd (A : ℝ) (j : ℕ)
    (hd : ((2*j+1:ℕ):ℝ) < 2*A-1) :
    (∫ x : ℝ, x^(2*j+1)*cauchyWeight A x) = 0 := by
  rw [integral_cauchyMonomial A (2*j+1) hd]
  simp [pow_add, pow_mul]

theorem integral_cauchyMonomial_even (A : ℝ) (j : ℕ)
    (hd : ((2*j:ℕ):ℝ) < 2*A-1) :
    (∫ x : ℝ, x^(2*j)*cauchyWeight A x) =
      Real.Gamma ((j:ℝ)+1/2) * Real.Gamma (A-(j:ℝ)-1/2) / Real.Gamma A := by
  rw [integral_cauchyMonomial A (2*j) hd]
  have he : (((2*j:ℕ):ℝ)+1)/2 = (j:ℝ)+1/2 := by push_cast; ring
  rw [he, show A-((j:ℝ)+1/2)=A-(j:ℝ)-1/2 by ring]
  simp only [pow_mul, neg_one_sq, one_pow]
  ring

private theorem cauchy_moment_recurrence (A : ℝ) (d : ℕ)
    (hd : ((d+2:ℕ):ℝ) < 2*A-1) :
    (2*A-(d:ℝ)-3)*(∫ x : ℝ, x^(d+2)*cauchyWeight A x) =
      ((d:ℝ)+1)*(∫ x : ℝ, x^d*cauchyWeight A x) := by
  have hd0 : (d:ℝ)<2*A-1 := by push_cast at hd; linarith
  rw [integral_cauchyMonomial A (d+2) hd, integral_cauchyMonomial A d hd0]
  have ha : ((d:ℝ)+1)/2 ≠ 0 := by positivity
  have hb : A-((d:ℝ)+1)/2-1 ≠ 0 := by push_cast at hd; linarith
  have hshift : (((d+2:ℕ):ℝ)+1)/2 = ((d:ℝ)+1)/2+1 := by push_cast; ring
  have hbshift : A-(((d+2:ℕ):ℝ)+1)/2 = A-((d:ℝ)+1)/2-1 := by push_cast; ring
  have hgb := Real.Gamma_add_one hb
  rw [show A-((d:ℝ)+1)/2-1+1 = A-((d:ℝ)+1)/2 by ring] at hgb
  rw [hshift, Real.Gamma_add_one ha]
  rw [show A-(((d:ℝ)+1)/2+1)=A-((d:ℝ)+1)/2-1 by ring]
  rw [hgb]
  simp only [pow_add, neg_one_sq, mul_one]
  ring

private theorem stein_monomial_eval (A : ℝ) (d : ℕ) (x : ℝ) :
    (((1+X^2)*(X^(d+1) : ℝ[X]).derivative - 2*C (A-1)*X*X^(d+1)).eval x) *
      cauchyWeight A x =
      ((d:ℝ)+1)*(x^d*cauchyWeight A x) +
        ((d:ℝ)+3-2*A)*(x^(d+2)*cauchyWeight A x) := by
  simp only [derivative_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    eval_sub, eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_ofNat, eval_C]
  simp only [pow_succ]
  ring

private theorem stein_monomial (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<2*A-2) :
    Integrable (fun x : ℝ =>
      (((1+X^2)*(X^n : ℝ[X]).derivative-2*C (A-1)*X*X^n).eval x)*cauchyWeight A x) ∧
    cauchyPolynomialIntegral A ((1+X^2)*(X^n : ℝ[X]).derivative-2*C (A-1)*X*X^n) = 0 := by
  cases n with
  | zero =>
    have h1 : (1:ℝ)<2*A-1 := by norm_num at hn; linarith
    have hi := integrable_cauchyMonomial A 1 (by simpa using h1)
    have he (x : ℝ) :
        (((1+X^2)*(X^0 : ℝ[X]).derivative-2*C (A-1)*X*X^0).eval x)*cauchyWeight A x =
          (-2*(A-1))*(x^1*cauchyWeight A x) := by simp; ring
    constructor
    · simp_rw [he]
      exact hi.const_mul _
    · unfold cauchyPolynomialIntegral
      simp_rw [he]
      rw [integral_const_mul]
      have hm := integral_cauchyMonomial_odd A 0 (by simpa using h1)
      simpa using congrArg (fun y : ℝ => (-2*(A-1))*y) hm
  | succ d =>
    have h2 : ((d+2:ℕ):ℝ)<2*A-1 := by push_cast at hn ⊢; linarith
    have h0 : (d:ℝ)<2*A-1 := by push_cast at h2; linarith
    constructor
    · simp only [stein_monomial_eval]
      exact ((integrable_cauchyMonomial A d h0).const_mul _).add
        ((integrable_cauchyMonomial A (d+2) h2).const_mul _)
    · unfold cauchyPolynomialIntegral
      simp only [stein_monomial_eval]
      rw [integral_add ((integrable_cauchyMonomial A d h0).const_mul _)
        ((integrable_cauchyMonomial A (d+2) h2).const_mul _)]
      simp only [integral_const_mul]
      have hm := cauchy_moment_recurrence A d h2
      nlinarith

private theorem stein_sum (A : ℝ) (p : ℝ[X]) :
    (1+X^2)*p.derivative-2*C (A-1)*X*p =
      ∑ d ∈ Finset.range (p.natDegree+1),
        C (p.coeff d)*((1+X^2)*(X^d : ℝ[X]).derivative-2*C (A-1)*X*X^d) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring

private theorem stein_weight_sum (A : ℝ) (p : ℝ[X]) (x : ℝ) :
    (((1+X^2)*p.derivative-2*C (A-1)*X*p).eval x)*cauchyWeight A x =
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d *
        ((((1+X^2)*(X^d : ℝ[X]).derivative-2*C (A-1)*X*X^d).eval x)*cauchyWeight A x) := by
  rw [stein_sum]
  simp [Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]

theorem integrable_cauchyStein (A : ℝ) (p : ℝ[X])
    (hd : (p.natDegree:ℝ)<2*A-2) :
    Integrable (fun x : ℝ =>
      (((1+X^2)*p.derivative-2*C (A-1)*X*p).eval x)*cauchyWeight A x) := by
  simp only [stein_weight_sum A p]
  apply integrable_finsetSum
  intro d hmem
  apply Integrable.const_mul
  exact (stein_monomial A d (lt_of_le_of_lt
    (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hmem)) hd)).1

theorem cauchyPolynomialIntegral_stein (A : ℝ) (p : ℝ[X])
    (hd : (p.natDegree:ℝ)<2*A-2) :
    cauchyPolynomialIntegral A ((1+X^2)*p.derivative-2*C (A-1)*X*p) = 0 := by
  unfold cauchyPolynomialIntegral
  simp only [stein_weight_sum A p]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro d hmem
    rw [integral_const_mul]
    have hm := (stein_monomial A d (lt_of_le_of_lt
      (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hmem)) hd)).2
    change _ * cauchyPolynomialIntegral A _ = 0
    rw [hm, mul_zero]
  · intro d hmem
    apply Integrable.const_mul
    exact (stein_monomial A d (lt_of_le_of_lt
      (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hmem)) hd)).1

end CauchyMoments
end
