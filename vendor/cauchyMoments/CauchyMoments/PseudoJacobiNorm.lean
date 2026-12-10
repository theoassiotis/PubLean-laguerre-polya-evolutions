/- Actual squared norms of the real pseudo-Jacobi polynomials. -/
module
public import CauchyMoments.PseudoJacobiOrthogonality
public import CauchyMoments.PseudoJacobiRecurrence
public import CauchyMoments.CauchyPolynomialIntegral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual pseudo-Jacobi squared norms

The norm constructor requires the strict square-integrability inequality
`n < A - 1/2`; it derives the weaker formal polynomial inequality `n < A`
internally. Positivity therefore holds for every value of the norm carrier.

The actual norm recurrence and its closed Gamma formula retain the additional
formal inequality `n + 1 < A`, used to construct the next polynomial. They
require no square integrability of that next polynomial. This range suffices
for the finite Cauchy kernel with `A = N + s`, `s > 0`, and `n ≤ N - 1`.
The general Gamma formula is supporting mathematics reconstructed from the
monic normalization; it is not attributed to a numbered equation in the paper.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

@[expose] def pseudoJacobiNorm (A : ℝ) (n : ℕ) (hL2 : (n:ℝ)<A-1/2) : ℝ :=
  cauchyPolynomialIntegral A
    (pseudoJacobiPolynomial A n (by linarith)*pseudoJacobiPolynomial A n (by linarith))

theorem integrable_pseudoJacobiSquare (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A)
    (hL2 : (n:ℝ)<A-1/2) :
    Integrable (fun x : ℝ =>
      (pseudoJacobiPolynomial A n hn*pseudoJacobiPolynomial A n hn).eval x*cauchyWeight A x) := by
  apply integrable_cauchyPolynomial
  have hd : (pseudoJacobiPolynomial A n hn*pseudoJacobiPolynomial A n hn).natDegree ≤
      (pseudoJacobiPolynomial A n hn).natDegree+(pseudoJacobiPolynomial A n hn).natDegree :=
    natDegree_mul_le
  rw [natDegree_pseudoJacobiPolynomial] at hd
  have hc : ((pseudoJacobiPolynomial A n hn*pseudoJacobiPolynomial A n hn).natDegree:ℝ) ≤
      (n:ℝ)+(n:ℝ) := by exact_mod_cast hd
  linarith

private theorem continuous_cauchyWeight (A : ℝ) : Continuous (cauchyWeight A) := by
  unfold cauchyWeight
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    left
    positivity

theorem pseudoJacobiNorm_pos (A : ℝ) (n : ℕ) (hL2 : (n:ℝ)<A-1/2) :
    0 < pseudoJacobiNorm A n hL2 := by
  have hn : (n:ℝ)<A := by linarith
  let p := pseudoJacobiPolynomial A n hn
  have hp : p ≠ 0 := pseudoJacobiPolynomial_ne_zero A n hn
  have hex : ∃ x : ℝ, p.eval x ≠ 0 := by
    by_contra h
    apply hp
    apply Polynomial.funext
    intro x
    simpa using not_exists_not.mp h x
  obtain ⟨x,hx⟩ := hex
  unfold pseudoJacobiNorm cauchyPolynomialIntegral
  apply integral_pos_of_integrable_nonneg_nonzero (x:=x)
  · exact ((p*p).continuous).mul (continuous_cauchyWeight A)
  · exact integrable_pseudoJacobiSquare A n hn hL2
  · intro y
    simp only [eval_mul]
    exact mul_nonneg (mul_self_nonneg _) (cauchyWeight_pos A y).le
  · simp only [eval_mul]
    exact mul_ne_zero (mul_ne_zero hx hx) (cauchyWeight_pos A x).ne'

theorem pseudoJacobiNorm_ne_zero (A : ℝ) (n : ℕ) (hL2 : (n:ℝ)<A-1/2) :
    pseudoJacobiNorm A n hL2 ≠ 0 :=
  (pseudoJacobiNorm_pos A n hL2).ne'

theorem pseudoJacobiNorm_zero (A : ℝ) (hL2 : ((0:ℕ):ℝ)<A-1/2) :
    pseudoJacobiNorm A 0 hL2 = Real.sqrt Real.pi*Real.Gamma (A-1/2)/Real.Gamma A := by
  unfold pseudoJacobiNorm cauchyPolynomialIntegral
  simp only [pseudoJacobiPolynomial, Nat.zero_div, zero_add, Finset.sum_range_one,
    pseudoJacobiCoefficient_zero, map_one, Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul,
    eval_one]
  have hm := integral_cauchyMonomial_even A 0 (by norm_num at hL2 ⊢; linarith)
  simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, sub_zero,
    Real.Gamma_one_half_eq] using hm

private theorem norm_ratio_of_recurrence (A b c : ℝ) (p q r t : ℝ[X])
    (hrecq : q = X*p-C b*r) (hrecp : p = X*r-C c*t)
    (hiX : Integrable (fun x : ℝ => (X*p*r).eval x*cauchyWeight A x))
    (hir : Integrable (fun x : ℝ => (r*r).eval x*cauchyWeight A x))
    (hit : Integrable (fun x : ℝ => (p*t).eval x*cauchyWeight A x))
    (hoq : cauchyPolynomialIntegral A (q*r) = 0)
    (hot : cauchyPolynomialIntegral A (p*t) = 0) :
    cauchyPolynomialIntegral A (p*p) = b*cauchyPolynomialIntegral A (r*r) := by
  have hp : p*p = X*p*r-C c*(p*t) := by
    calc
      _ = p*(X*r-C c*t) := congrArg (fun z : ℝ[X] => p*z) hrecp
      _ = _ := by ring
  have hq : q*r = X*p*r-C b*(r*r) := by rw [hrecq]; ring
  have hib : Integrable (fun x : ℝ => (C b*(r*r)).eval x*cauchyWeight A x) := by
    simpa only [eval_mul, eval_C, mul_assoc] using hir.const_mul b
  have hic : Integrable (fun x : ℝ => (C c*(p*t)).eval x*cauchyWeight A x) := by
    simpa only [eval_mul, eval_C, mul_assoc] using hit.const_mul c
  rw [hp, cauchyPolynomialIntegral_sub A _ _ hiX hic,
    cauchyPolynomialIntegral_C_mul, hot, mul_zero, sub_zero]
  rw [hq, cauchyPolynomialIntegral_sub A _ _ hiX hib,
    cauchyPolynomialIntegral_C_mul] at hoq
  linarith

theorem pseudoJacobiNorm_recurrence (A : ℝ) (n : ℕ)
    (hL2 : (n:ℝ)<A-1/2) (hprevL2 : ((n-1:ℕ):ℝ)<A-1/2)
    (hnext : (n:ℝ)+1<A) (hn1 : 1≤n) :
    pseudoJacobiNorm A n hL2 =
      pseudoJacobiBeta A n*pseudoJacobiNorm A (n-1) hprevL2 := by
  have hn : (n:ℝ)<A := by linarith
  have hr : ((n-1:ℕ):ℝ)<A := by linarith
  have ht : ((n-2:ℕ):ℝ)<A :=
    lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 2) hn
  have hq : ((n+1:ℕ):ℝ)<A := by exact_mod_cast hnext
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hq
  let r := pseudoJacobiPolynomial A (n-1) hr
  let t := pseudoJacobiPolynomial A (n-2) ht
  have hrecq : q = X*p-C (pseudoJacobiBeta A n)*r :=
    pseudoJacobiPolynomial_recurrence_all A n hn hnext
  have hrecp : p = X*r-C (pseudoJacobiBeta A (n-1))*t := by
    have hl : ((n-1:ℕ):ℝ)+1<A := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      linarith
    have he := pseudoJacobiPolynomial_recurrence_all A (n-1) hr hl
    have hind : n-1+1=n := Nat.sub_add_cancel hn1
    have htind : n-1-1=n-2 := by omega
    simpa only [hind, htind, p, r, t] using he
  have hsumqr : ((n+1:ℕ):ℝ)+((n-1:ℕ):ℝ)<2*A-1 := by
    rw [Nat.cast_sub hn1, Nat.cast_add, Nat.cast_one]
    linarith
  have hsumpt : (n:ℝ)+((n-2:ℕ):ℝ)<2*A-1 := by
    have hle : ((n-2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    linarith
  have hiqr : Integrable (fun x : ℝ => (q*r).eval x*cauchyWeight A x) := by
    simpa only [eval_mul, q, r] using
      integrable_pseudoJacobi_mul_of_sum_lt A (n+1) (n-1) hq hr hsumqr
  have hir : Integrable (fun x : ℝ => (r*r).eval x*cauchyWeight A x) :=
    integrable_pseudoJacobiSquare A (n-1) hr hprevL2
  have hit : Integrable (fun x : ℝ => (p*t).eval x*cauchyWeight A x) := by
    simpa only [eval_mul, p, t] using
      integrable_pseudoJacobi_mul_of_sum_lt A n (n-2) hn ht hsumpt
  have hiX : Integrable (fun x : ℝ => (X*p*r).eval x*cauchyWeight A x) := by
    have he : X*p*r=q*r+C (pseudoJacobiBeta A n)*(r*r) := by rw [hrecq]; ring
    rw [he]
    simp only [eval_add, eval_mul, eval_C, add_mul, mul_assoc] at hiqr hir ⊢
    exact hiqr.add (hir.const_mul _)
  have hoq : cauchyPolynomialIntegral A (q*r)=0 :=
    cauchyPolynomialIntegral_pseudoJacobi_mul_of_sum_lt A (n+1) (n-1) hq hr hsumqr (by omega)
  have hot : cauchyPolynomialIntegral A (p*t)=0 :=
    cauchyPolynomialIntegral_pseudoJacobi_mul_of_sum_lt A n (n-2) hn ht hsumpt (by omega)
  exact norm_ratio_of_recurrence A (pseudoJacobiBeta A n) (pseudoJacobiBeta A (n-1))
    p q r t hrecq hrecp hiX hir hit hoq hot

/-- The explicit Gamma expression for the squared norm; equality to the actual
integral is proved separately below. -/
@[expose] def pseudoJacobiGammaNorm (A : ℝ) (n : ℕ) : ℝ :=
  (n.factorial:ℝ)*Real.sqrt Real.pi*Real.Gamma (A-(n:ℝ)-1/2)*
    Real.Gamma (2*A-2*(n:ℝ)) /
      (Real.Gamma (A-(n:ℝ))*Real.Gamma (2*A-(n:ℝ)))

private theorem gammaNorm_step (A : ℝ) (n : ℕ)
    (hn : ((n+1:ℕ):ℝ)<A-1/2) :
    pseudoJacobiGammaNorm A (n+1) =
      (((n:ℝ)+1)*(2*A-((n:ℝ)+1)) /
        ((2*A-2*((n:ℝ)+1)-1)*(2*A-2*((n:ℝ)+1)+1)))*pseudoJacobiGammaNorm A n := by
  let B := A-((n:ℝ)+1)
  have hB : 1/2 < B := by dsimp [B]; push_cast at hn; linarith
  have hB0 : B ≠ 0 := by linarith
  have hBhalf : B-1/2 ≠ 0 := by linarith
  have h2B : 2*B ≠ 0 := by positivity
  have h2B1 : 2*B+1 ≠ 0 := by linarith
  have hC : 2*A-((n:ℝ)+1) ≠ 0 := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [B] at hB
    linarith
  have gB := Real.Gamma_add_one hB0
  have gBh := Real.Gamma_add_one hBhalf
  have g2B := Real.Gamma_add_one h2B
  have g2B1 := Real.Gamma_add_one h2B1
  have gC := Real.Gamma_add_one hC
  rw [show B-1/2+1=B+1/2 by ring] at gBh
  unfold pseudoJacobiGammaNorm
  rw [Nat.factorial_succ]
  push_cast
  have e0 : A-(n:ℝ) = B+1 := by dsimp [B]; ring
  have e1 : A-((n:ℝ)+1) = B := rfl
  have e2 : A-(n:ℝ)-1/2 = B+1/2 := by dsimp [B]; ring
  have e3 : A-((n:ℝ)+1)-1/2 = B-1/2 := rfl
  have e4 : 2*A-2*(n:ℝ) = (2*B+1)+1 := by dsimp [B]; ring
  have e5 : 2*A-2*((n:ℝ)+1) = 2*B := by dsimp [B]; ring
  have e6 : 2*A-(n:ℝ) = (2*A-((n:ℝ)+1))+1 := by ring
  rw [e2,e3,e4,e5,e6,e0,e1,gB,gBh,g2B1,g2B,gC]
  have hgmB : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgmC : Real.Gamma (2*A-((n:ℝ)+1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [B] at hB
      linarith)).ne'
  have hm : 2*B-1 ≠ 0 := by linarith
  field_simp [hB0,hgmB,hgmC,hC,hm,h2B1,hBhalf]
  ring_nf
  calc
    _ = Real.Gamma (-1/2+B)*((-1+B*2)*(-1+B*2)⁻¹) := by
      rw [mul_inv_cancel₀ (by linarith : (-1+B*2) ≠ 0), mul_one]
    _ = _ := by ring

private theorem gammaNorm_zero (A : ℝ) (hA : 1/2<A) :
    pseudoJacobiGammaNorm A 0 =
      Real.sqrt Real.pi*Real.Gamma (A-1/2)/Real.Gamma A := by
  unfold pseudoJacobiGammaNorm
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, sub_zero, mul_zero, one_mul]
  have hgA : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2A : Real.Gamma (2*A) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hgA,hg2A]

/-- The actual norm equals its Gamma expression in the range needed for the
finite Cauchy kernel. The additional formal next-polynomial bound is explicit. -/
theorem pseudoJacobiNorm_eq_gamma (A : ℝ) (n : ℕ)
    (hL2 : (n:ℝ)<A-1/2) (hnext : (n:ℝ)+1<A) :
    pseudoJacobiNorm A n hL2 = pseudoJacobiGammaNorm A n := by
  revert hL2 hnext
  induction n with
  | zero =>
    intro hL2 hnext
    rw [pseudoJacobiNorm_zero, gammaNorm_zero A (by norm_num at hL2; linarith)]
  | succ n ih =>
    intro hL2 hnext
    have hp : (n:ℝ)<A-1/2 := by push_cast at hL2; linarith
    have hpnext : (n:ℝ)+1<A := by push_cast at hnext; linarith
    have hre := pseudoJacobiNorm_recurrence A (n+1) hL2 (by simpa using hp)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hnext) (by omega)
    have hre' : pseudoJacobiNorm A (n+1) hL2 =
        pseudoJacobiBeta A (n+1)*pseudoJacobiNorm A n hp := by
      simpa only [Nat.add_sub_cancel] using hre
    rw [hre', ih hp hpnext]
    simpa only [pseudoJacobiBeta, Nat.cast_add, Nat.cast_one] using
      (gammaNorm_step A n hL2).symm

theorem pseudoJacobiNorm_eq_gamma_expression (A : ℝ) (n : ℕ)
    (hL2 : (n:ℝ)<A-1/2) (hnext : (n:ℝ)+1<A) :
    pseudoJacobiNorm A n hL2 =
      (n.factorial:ℝ)*Real.sqrt Real.pi*Real.Gamma (A-(n:ℝ)-1/2)*
        Real.Gamma (2*A-2*(n:ℝ)) /
          (Real.Gamma (A-(n:ℝ))*Real.Gamma (2*A-(n:ℝ))) :=
  pseudoJacobiNorm_eq_gamma A n hL2 hnext

end CauchyMoments
end
