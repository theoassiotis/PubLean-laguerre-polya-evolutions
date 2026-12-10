/- Orthogonality from the pseudo-Jacobi Green identity and actual Cauchy integrals. -/
module
public import CauchyMoments.PseudoJacobiPolynomial
public import CauchyMoments.CauchyPolynomialIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem pseudoJacobi_green_identity (A : ℝ) (p q : ℝ[X]) :
    (1+X^2)*(p*q.derivative-p.derivative*q).derivative -
      2*C (A-1)*X*(p*q.derivative-p.derivative*q) =
    p*pseudoJacobiOperator A q - pseudoJacobiOperator A p*q := by
  simp only [pseudoJacobiOperator, derivative_sub, derivative_mul]
  ring

theorem natDegree_polynomial_wronskian_le (p q : ℝ[X]) :
    (p*q.derivative-p.derivative*q).natDegree ≤ p.natDegree+q.natDegree-1 := by
  by_cases hp : p.natDegree = 0
  · rw [derivative_of_natDegree_zero hp, zero_mul, sub_zero]
    apply natDegree_mul_le.trans
    have hd := natDegree_derivative_le q
    omega
  by_cases hq : q.natDegree = 0
  · rw [derivative_of_natDegree_zero hq, mul_zero, zero_sub, natDegree_neg]
    apply natDegree_mul_le.trans
    have hd := natDegree_derivative_le p
    omega
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have hd := natDegree_derivative_le q
    omega
  · apply natDegree_mul_le.trans
    have hd := natDegree_derivative_le p
    omega

theorem pseudoJacobi_eigenvalue_sub_ne_zero (A : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A-1/2) (hm : (m:ℝ)<A-1/2) (hne : n ≠ m) :
    (m:ℝ)*((m:ℝ)+1-2*A) - (n:ℝ)*((n:ℝ)+1-2*A) ≠ 0 := by
  have hmn : (m:ℝ)-(n:ℝ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hne.symm
  have hsum : (m:ℝ)+(n:ℝ)+1-2*A < 0 := by linarith
  rw [show (m:ℝ)*((m:ℝ)+1-2*A) - (n:ℝ)*((n:ℝ)+1-2*A) =
    ((m:ℝ)-(n:ℝ))*((m:ℝ)+(n:ℝ)+1-2*A) by ring]
  exact mul_ne_zero hmn (ne_of_lt hsum)

theorem wronskian_degree_admissible (A : ℝ) (p q : ℝ[X]) (n m : ℕ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m)
    (hn : (n:ℝ)<A-1/2) (hm : (m:ℝ)<A-1/2) (hne : n ≠ m) :
    ((p*q.derivative-p.derivative*q).natDegree:ℝ) < 2*A-2 := by
  have hpos : 1 ≤ n+m := by omega
  have hdeg := (natDegree_polynomial_wronskian_le p q).trans
    (Nat.sub_le_sub_right (Nat.add_le_add hp hq) 1)
  have hcast : ((p*q.derivative-p.derivative*q).natDegree:ℝ) ≤
      ((n+m-1:ℕ):ℝ) := by exact_mod_cast hdeg
  have heq : ((n+m-1:ℕ):ℝ) = (n:ℝ)+(m:ℝ)-1 := by
    rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one]
  rw [heq] at hcast
  linarith

theorem pseudoJacobi_eigenvalue_sub_ne_zero_of_sum_lt (A : ℝ) (n m : ℕ)
    (hsum : (n:ℝ)+(m:ℝ)<2*A-1) (hne : n ≠ m) :
    (m:ℝ)*((m:ℝ)+1-2*A) - (n:ℝ)*((n:ℝ)+1-2*A) ≠ 0 := by
  have hmn : (m:ℝ)-(n:ℝ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hne.symm
  have hs : (m:ℝ)+(n:ℝ)+1-2*A < 0 := by linarith
  rw [show (m:ℝ)*((m:ℝ)+1-2*A) - (n:ℝ)*((n:ℝ)+1-2*A) =
    ((m:ℝ)-(n:ℝ))*((m:ℝ)+(n:ℝ)+1-2*A) by ring]
  exact mul_ne_zero hmn (ne_of_lt hs)

theorem wronskian_degree_admissible_of_sum_lt (A : ℝ) (p q : ℝ[X]) (n m : ℕ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m)
    (hsum : (n:ℝ)+(m:ℝ)<2*A-1) (hne : n ≠ m) :
    ((p*q.derivative-p.derivative*q).natDegree:ℝ) < 2*A-2 := by
  have hpos : 1 ≤ n+m := by omega
  have hdeg := (natDegree_polynomial_wronskian_le p q).trans
    (Nat.sub_le_sub_right (Nat.add_le_add hp hq) 1)
  have hcast : ((p*q.derivative-p.derivative*q).natDegree:ℝ) ≤
      ((n+m-1:ℕ):ℝ) := by exact_mod_cast hdeg
  have heq : ((n+m-1:ℕ):ℝ) = (n:ℝ)+(m:ℝ)-1 := by
    rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one]
  rw [heq] at hcast
  linarith

theorem cauchyPolynomialIntegral_pseudoJacobi_mul_of_sum_lt (A : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A) (hm : (m:ℝ)<A)
    (hsum : (n:ℝ)+(m:ℝ)<2*A-1) (hne : n ≠ m) :
    cauchyPolynomialIntegral A
      (pseudoJacobiPolynomial A n hn * pseudoJacobiPolynomial A m hm) = 0 := by
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A m hm
  have hdp : p.natDegree = n := natDegree_pseudoJacobiPolynomial A n _
  have hdq : q.natDegree = m := natDegree_pseudoJacobiPolynomial A m _
  have hdeg := wronskian_degree_admissible_of_sum_lt A p q n m
    (by rw [hdp]) (by rw [hdq]) hsum hne
  have he := cauchyPolynomialIntegral_stein A (p*q.derivative-p.derivative*q) hdeg
  have hpoly : (1+X^2)*(p*q.derivative-p.derivative*q).derivative -
      2*C (A-1)*X*(p*q.derivative-p.derivative*q) =
      C ((m:ℝ)*((m:ℝ)+1-2*A)-(n:ℝ)*((n:ℝ)+1-2*A))*(p*q) := by
    rw [pseudoJacobi_green_identity,
      show pseudoJacobiOperator A p = C ((n:ℝ)*((n:ℝ)+1-2*A))*p from
        pseudoJacobiPolynomial_eigen A n _,
      show pseudoJacobiOperator A q = C ((m:ℝ)*((m:ℝ)+1-2*A))*q from
        pseudoJacobiPolynomial_eigen A m _]
    rw [map_sub]
    ring
  rw [hpoly, cauchyPolynomialIntegral_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left
    (pseudoJacobi_eigenvalue_sub_ne_zero_of_sum_lt A n m hsum hne)

theorem integrable_pseudoJacobi_mul_of_sum_lt (A : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A) (hm : (m:ℝ)<A)
    (hsum : (n:ℝ)+(m:ℝ)<2*A-1) :
    MeasureTheory.Integrable (fun x : ℝ =>
      (pseudoJacobiPolynomial A n hn).eval x *
      (pseudoJacobiPolynomial A m hm).eval x * cauchyWeight A x) := by
  have hd := natDegree_mul_le (p := pseudoJacobiPolynomial A n hn)
    (q := pseudoJacobiPolynomial A m hm)
  rw [natDegree_pseudoJacobiPolynomial, natDegree_pseudoJacobiPolynomial] at hd
  have hdc : (((pseudoJacobiPolynomial A n hn) *
      (pseudoJacobiPolynomial A m hm)).natDegree:ℝ) ≤ (n:ℝ)+(m:ℝ) := by
    exact_mod_cast hd
  simpa only [eval_mul] using integrable_cauchyPolynomial A
    (pseudoJacobiPolynomial A n hn * pseudoJacobiPolynomial A m hm) (lt_of_le_of_lt hdc hsum)

theorem integrable_pseudoJacobi_mul (A : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A-1/2) (hm : (m:ℝ)<A-1/2) :
    MeasureTheory.Integrable (fun x : ℝ =>
      (pseudoJacobiPolynomial A n (by linarith)).eval x *
      (pseudoJacobiPolynomial A m (by linarith)).eval x * cauchyWeight A x) := by
  exact integrable_pseudoJacobi_mul_of_sum_lt A n m (by linarith) (by linarith) (by linarith)

theorem cauchyPolynomialIntegral_pseudoJacobi_mul (A : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A-1/2) (hm : (m:ℝ)<A-1/2) (hne : n ≠ m) :
    cauchyPolynomialIntegral A
      (pseudoJacobiPolynomial A n (by linarith) *
        pseudoJacobiPolynomial A m (by linarith)) = 0 := by
  exact cauchyPolynomialIntegral_pseudoJacobi_mul_of_sum_lt A n m
    (by linarith) (by linarith) (by linarith) hne

theorem integral_pseudoJacobi_mul (A : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A-1/2) (hm : (m:ℝ)<A-1/2) (hne : n ≠ m) :
    (∫ x : ℝ, (pseudoJacobiPolynomial A n (by linarith)).eval x *
      (pseudoJacobiPolynomial A m (by linarith)).eval x * cauchyWeight A x) = 0 := by
  simpa only [cauchyPolynomialIntegral, eval_mul] using
    cauchyPolynomialIntegral_pseudoJacobi_mul A n m hn hm hne

theorem integrable_polynomial_mul_of_degree_le (A : ℝ) (p q : ℝ[X]) (n m : ℕ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m)
    (hbound : (n:ℝ)+(m:ℝ)<2*A-1) :
    MeasureTheory.Integrable (fun x : ℝ => (p*q).eval x*cauchyWeight A x) := by
  apply integrable_cauchyPolynomial
  have hd := natDegree_mul_le (p := p) (q := q)
  have hdn : (p*q).natDegree ≤ n+m := hd.trans (Nat.add_le_add hp hq)
  have hdc : ((p*q).natDegree:ℝ) ≤ (n:ℝ)+(m:ℝ) := by exact_mod_cast hdn
  linarith

theorem cauchyPolynomialIntegral_pseudoJacobi_mul_lower_natDegree (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A-1/2) (q : ℝ[X]) (hq : q.natDegree<n) :
    cauchyPolynomialIntegral A (pseudoJacobiPolynomial A n (by linarith)*q)=0 := by
  generalize hd : q.natDegree = d at *
  induction d using Nat.strong_induction_on generalizing q with
  | h d ih =>
    by_cases hq0 : q=0
    · simp [hq0, cauchyPolynomialIntegral_zero]
    have hdL2 : (d:ℝ)<A-1/2 := by
      have hdn : (d:ℝ)<n := by exact_mod_cast hq
      linarith
    let r := C q.leadingCoeff*pseudoJacobiPolynomial A d (by linarith)
    have hrdeg : r.natDegree=d := by
      dsimp [r]
      rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hq0), natDegree_pseudoJacobiPolynomial]
    have hr0 : r≠0 := by
      apply mul_ne_zero
      · exact C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0)
      · exact pseudoJacobiPolynomial_ne_zero A d _
    have hrlead : r.leadingCoeff=q.leadingCoeff := by
      exact (monic_pseudoJacobiPolynomial A d _).leadingCoeff_C_mul _
    have hdrops : (q-r).degree < q.degree := by
      apply degree_sub_lt_left _ hq0 hrlead.symm
      rw [degree_eq_natDegree hq0, degree_eq_natDegree hr0, hd, hrdeg]
    have hrest : cauchyPolynomialIntegral A
        (pseudoJacobiPolynomial A n (by linarith)*(q-r))=0 := by
      by_cases hrest0 : q-r=0
      · simp [hrest0, cauchyPolynomialIntegral_zero]
      have hrestdeg : (q-r).natDegree<d := by
        apply (natDegree_lt_iff_degree_lt hrest0).mpr
        simpa only [degree_eq_natDegree hq0, hd] using hdrops
      exact ih _ hrestdeg (q-r) rfl (lt_trans hrestdeg hq)
    have hmain : cauchyPolynomialIntegral A
        (pseudoJacobiPolynomial A n (by linarith)*r)=0 := by
      have he := cauchyPolynomialIntegral_pseudoJacobi_mul A n d hn hdL2 (Nat.ne_of_gt hq)
      have hpoly : pseudoJacobiPolynomial A n (by linarith)*r =
          C q.leadingCoeff*(pseudoJacobiPolynomial A n (by linarith)*
            pseudoJacobiPolynomial A d (by linarith)) := by dsimp [r]; ring
      rw [hpoly, cauchyPolynomialIntegral_C_mul, he, mul_zero]
    have hbound : (n:ℝ)+(d:ℝ)<2*A-1 := by linarith
    have hip := integrable_polynomial_mul_of_degree_le A
      (pseudoJacobiPolynomial A n (by linarith)) q n d
      (by rw [natDegree_pseudoJacobiPolynomial]) (by omega) hbound
    have hir := integrable_polynomial_mul_of_degree_le A
      (pseudoJacobiPolynomial A n (by linarith)) r n d
      (by rw [natDegree_pseudoJacobiPolynomial]) (by omega) hbound
    rw [mul_sub, cauchyPolynomialIntegral_sub A _ _ hip hir, hmain, sub_zero] at hrest
    exact hrest

theorem cauchyPolynomialIntegral_pseudoJacobi_mul_lower (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A-1/2) (q : ℝ[X]) (hq : q.degree<(n:WithBot ℕ)) :
    cauchyPolynomialIntegral A (pseudoJacobiPolynomial A n (by linarith)*q)=0 := by
  by_cases hq0 : q=0
  · simp [hq0, cauchyPolynomialIntegral_zero]
  exact cauchyPolynomialIntegral_pseudoJacobi_mul_lower_natDegree A n hn q
    ((natDegree_lt_iff_degree_lt hq0).mpr hq)

theorem integral_pseudoJacobi_mul_lower (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A-1/2) (q : ℝ[X]) (hq : q.degree<(n:WithBot ℕ)) :
    (∫ x : ℝ, (pseudoJacobiPolynomial A n (by linarith)).eval x *
      q.eval x * cauchyWeight A x) = 0 := by
  simpa only [cauchyPolynomialIntegral, eval_mul] using
    cauchyPolynomialIntegral_pseudoJacobi_mul_lower A n hn q hq

end CauchyMoments
end
