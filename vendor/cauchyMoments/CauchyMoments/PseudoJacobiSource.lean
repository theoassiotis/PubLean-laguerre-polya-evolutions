/- The terminating pseudo-Jacobi expression in equation (14) of arXiv:2009.04752v2. -/
module
public import CauchyMoments.PseudoJacobiPolynomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The source pseudo-Jacobi formula

The literal terminating hypergeometric expression in equation (14) is expanded
in powers of `X - I`. The phase is `(-2 * I)^j`, since
`1 + I*x = I*(x - I)`. Its differential equation and monic leading term identify
it with the explicit real pseudo-Jacobi polynomial.

These algebraic results hold for `n < A`, where `A = s + N` in the paper.
Square-integrability requires the separate stronger bound `n < A - 1/2`.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def pseudoJacobiSourceCoefficient (A : ℝ) (n j : ℕ)
    (_hn : (n:ℝ)<A) : ℂ :=
  (ascPochhammer ℂ j).eval (-(n:ℂ)) *
    (ascPochhammer ℂ j).eval ((A:ℂ)-(n:ℂ)) /
    ((ascPochhammer ℂ j).eval (2*(A:ℂ)-2*(n:ℂ)) * (j.factorial:ℂ)) *
      (-2*Complex.I)^j

@[expose] def pseudoJacobiSourcePolynomial (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), C (pseudoJacobiSourceCoefficient A n j hn) *
    (X-C Complex.I)^(n-j)

@[expose] def complexPseudoJacobiOperator (A : ℝ) (p : ℂ[X]) : ℂ[X] :=
  (1+X^2)*p.derivative.derivative - 2*C ((A:ℂ)-1)*X*p.derivative

@[expose] def complexPseudoJacobiResidual (A : ℝ) (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  complexPseudoJacobiOperator A p - C ((n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*p

theorem pseudoJacobiSourceCoefficient_zero (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    pseudoJacobiSourceCoefficient A n 0 hn = 1 := by
  simp [pseudoJacobiSourceCoefficient]

/-- The denominator in every term of the source's terminating series is nonzero. -/
theorem pseudoJacobiSource_denominator_ne_zero (A : ℝ) (n j : ℕ)
    (hn : (n:ℝ)<A) :
    (ascPochhammer ℂ j).eval (2*(A:ℂ)-2*(n:ℂ)) * (j.factorial:ℂ) ≠ 0 := by
  apply mul_ne_zero
  · intro he
    obtain ⟨l, hl, heq⟩ := (ascPochhammer_eval_eq_zero_iff j _).mp he
    have hreal := congrArg Complex.re heq
    norm_num at hreal
    have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  · exact_mod_cast Nat.factorial_ne_zero j

theorem pseudoJacobiSourceCoefficient_step (A : ℝ) (n j : ℕ) (hn : (n:ℝ)<A) :
    ((j:ℂ)+1)*(2*(A:ℂ)-2*(n:ℂ)+(j:ℂ))*pseudoJacobiSourceCoefficient A n (j+1) hn =
      2*Complex.I*((n:ℂ)-(j:ℂ))*((A:ℂ)-(n:ℂ)+(j:ℂ))*
        pseudoJacobiSourceCoefficient A n j hn := by
  have hb : 0 < (2*(A:ℂ)-2*(n:ℂ)).re := by
    norm_num
    linarith
  have hp : (ascPochhammer ℂ j).eval (2*(A:ℂ)-2*(n:ℂ)) ≠ 0 := by
    intro he
    obtain ⟨l, hl, heq⟩ := (ascPochhammer_eval_eq_zero_iff j _).mp he
    have hreal := congrArg Complex.re heq
    simp only [Complex.natCast_re, Complex.neg_re] at hreal
    have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hj1 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (show (j:ℝ)+1 ≠ 0 by positivity)
  have hb1 : 2*(A:ℂ)-2*(n:ℂ)+(j:ℂ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    norm_num at hb
    linarith
  simp only [pseudoJacobiSourceCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  generalize (ascPochhammer ℂ j).eval (-(n:ℂ)) = a at *
  generalize (ascPochhammer ℂ j).eval ((A:ℂ)-(n:ℂ)) = b at *
  generalize (ascPochhammer ℂ j).eval (2*(A:ℂ)-2*(n:ℂ)) = c at *
  simp only [div_eq_mul_inv, mul_inv_rev]
  generalize ((j:ℂ)+1) = t at *
  generalize (2*(A:ℂ)-2*(n:ℂ)+(j:ℂ)) = u at *
  field_simp
  ring

theorem natDegree_pseudoJacobiSourcePolynomial_le (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) : (pseudoJacobiSourcePolynomial A n hn).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using Nat.sub_le n j)

theorem coeff_pseudoJacobiSourcePolynomial_self (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) : (pseudoJacobiSourcePolynomial A n hn).coeff n = 1 := by
  rw [pseudoJacobiSourcePolynomial, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp only [pseudoJacobiSourceCoefficient_zero, map_one, one_mul, Nat.sub_zero]
    have hd : ((X-C Complex.I : ℂ[X])^n).natDegree = n := by
      simp [natDegree_pow]
    have hc := ((monic_X_sub_C Complex.I).pow n).leadingCoeff
    simpa only [← coeff_natDegree, hd] using hc
  · intro j hj hj0
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    have : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    omega
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

theorem natDegree_pseudoJacobiSourcePolynomial (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) : (pseudoJacobiSourcePolynomial A n hn).natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_pseudoJacobiSourcePolynomial_le A n hn)
    (by rw [coeff_pseudoJacobiSourcePolynomial_self]; exact one_ne_zero)

theorem monic_pseudoJacobiSourcePolynomial (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) : (pseudoJacobiSourcePolynomial A n hn).Monic := by
  rw [Monic, ← coeff_natDegree, natDegree_pseudoJacobiSourcePolynomial,
    coeff_pseudoJacobiSourcePolynomial_self]

private theorem complexPseudoJacobiResidual_add (A : ℝ) (n : ℕ) (p q : ℂ[X]) :
    complexPseudoJacobiResidual A n (p+q) =
      complexPseudoJacobiResidual A n p + complexPseudoJacobiResidual A n q := by
  simp only [complexPseudoJacobiResidual, complexPseudoJacobiOperator, derivative_add]
  ring

private theorem complexPseudoJacobiResidual_C_mul (A : ℝ) (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    complexPseudoJacobiResidual A n (C c*p) = C c*complexPseudoJacobiResidual A n p := by
  simp only [complexPseudoJacobiResidual, complexPseudoJacobiOperator, derivative_C_mul]
  ring

private theorem complexPseudoJacobiOperator_basis (A : ℝ) (d : ℕ) :
    complexPseudoJacobiOperator A ((X-C Complex.I)^d) =
      C ((d:ℂ)*((d:ℂ)+1-2*(A:ℂ)))*(X-C Complex.I)^d +
      C (2*Complex.I*(d:ℂ)*((d:ℂ)-(A:ℂ)))*(X-C Complex.I)^(d-1) := by
  cases d with
  | zero => simp [complexPseudoJacobiOperator]
  | succ d =>
    cases d with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.cast_one, Nat.sub_self,
        complexPseudoJacobiOperator, derivative_sub, derivative_X, derivative_C,
        sub_zero, derivative_one, mul_zero, pow_zero, mul_one, zero_sub]
      simp only [map_mul, map_sub, map_add, map_ofNat, map_one]
      ring
    | succ d =>
      simp only [complexPseudoJacobiOperator, derivative_pow, derivative_sub,
        derivative_X, derivative_C, sub_zero, mul_one, derivative_mul,
        zero_mul, zero_add]
      push_cast
      have hI : (C Complex.I : ℂ[X])^2 = -1 := by
        rw [← C_pow, Complex.I_sq, C_neg, C_1]
      simp only [map_mul, map_sub, map_add, map_ofNat, map_one,
        pow_succ]
      ring_nf
      rw [hI]
      ring

private theorem complexPseudoJacobiResidual_basis (A : ℝ) (n d : ℕ) (c : ℂ) :
    complexPseudoJacobiResidual A n (C c*(X-C Complex.I)^d) =
      C (((d:ℂ)*((d:ℂ)+1-2*(A:ℂ))-(n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*c)*
        (X-C Complex.I)^d +
      C (2*Complex.I*(d:ℂ)*((d:ℂ)-(A:ℂ))*c)*(X-C Complex.I)^(d-1) := by
  rw [complexPseudoJacobiResidual_C_mul, complexPseudoJacobiResidual,
    complexPseudoJacobiOperator_basis]
  simp only [map_mul, map_sub, map_add]
  ring

private theorem pseudoJacobiSourceCoefficient_cancel (A : ℝ) (n j : ℕ)
    (hn : (n:ℝ)<A) (hj : j+1 ≤ n) :
    2*Complex.I*((n-j:ℕ):ℂ)*(((n-j:ℕ):ℂ)-(A:ℂ))*
      pseudoJacobiSourceCoefficient A n j hn +
    (((n-(j+1):ℕ):ℂ)*(((n-(j+1):ℕ):ℂ)+1-2*(A:ℂ))-
      (n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*pseudoJacobiSourceCoefficient A n (j+1) hn = 0 := by
  have hjn : j ≤ n := by omega
  rw [Nat.cast_sub hjn, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
  calc
    _ = ((j:ℂ)+1)*(2*(A:ℂ)-2*(n:ℂ)+(j:ℂ))*
        pseudoJacobiSourceCoefficient A n (j+1) hn -
      2*Complex.I*((n:ℂ)-(j:ℂ))*((A:ℂ)-(n:ℂ)+(j:ℂ))*
        pseudoJacobiSourceCoefficient A n j hn := by ring
    _ = 0 := by rw [pseudoJacobiSourceCoefficient_step]; ring

private theorem complexPseudoJacobiResidual_partial (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (m : ℕ) (hm : m ≤ n) :
    complexPseudoJacobiResidual A n
      (∑ j ∈ Finset.range (m+1), C (pseudoJacobiSourceCoefficient A n j hn)*
        (X-C Complex.I)^(n-j)) =
      C (2*Complex.I*((n-m:ℕ):ℂ)*(((n-m:ℕ):ℂ)-(A:ℂ))*
        pseudoJacobiSourceCoefficient A n m hn)*(X-C Complex.I)^(n-m-1) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pseudoJacobiSourceCoefficient_zero,
      Nat.sub_zero]
    rw [complexPseudoJacobiResidual_basis A n n 1]
    simp
  | succ m ih =>
    have hmn : m ≤ n := by omega
    rw [Finset.sum_range_succ, complexPseudoJacobiResidual_add, ih hmn,
      complexPseudoJacobiResidual_basis]
    have he : n-m-1 = n-(m+1) := by omega
    rw [he]
    calc
      _ = C (2*Complex.I*((n-m:ℕ):ℂ)*(((n-m:ℕ):ℂ)-(A:ℂ))*
          pseudoJacobiSourceCoefficient A n m hn +
          (((n-(m+1):ℕ):ℂ)*(((n-(m+1):ℕ):ℂ)+1-2*(A:ℂ))-
            (n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*
            pseudoJacobiSourceCoefficient A n (m+1) hn)*(X-C Complex.I)^(n-(m+1)) +
          C (2*Complex.I*((n-(m+1):ℕ):ℂ)*(((n-(m+1):ℕ):ℂ)-(A:ℂ))*
            pseudoJacobiSourceCoefficient A n (m+1) hn)*(X-C Complex.I)^(n-(m+1)-1) := by
        rw [map_add]
        ring
      _ = _ := by
        rw [pseudoJacobiSourceCoefficient_cancel A n m hn hm]
        simp

theorem complexPseudoJacobiOperator_sourcePolynomial (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) :
    complexPseudoJacobiOperator A (pseudoJacobiSourcePolynomial A n hn) =
      C ((n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*pseudoJacobiSourcePolynomial A n hn := by
  apply sub_eq_zero.mp
  change complexPseudoJacobiResidual A n (pseudoJacobiSourcePolynomial A n hn) = 0
  rw [pseudoJacobiSourcePolynomial, complexPseudoJacobiResidual_partial A n hn n le_rfl]
  simp

theorem complexPseudoJacobiOperator_add (A : ℝ) (p q : ℂ[X]) :
    complexPseudoJacobiOperator A (p+q) = complexPseudoJacobiOperator A p+complexPseudoJacobiOperator A q := by
  simp only [complexPseudoJacobiOperator, derivative_add]
  ring

theorem complexPseudoJacobiOperator_C_mul (A : ℝ) (c : ℂ) (p : ℂ[X]) :
    complexPseudoJacobiOperator A (C c*p) = C c*complexPseudoJacobiOperator A p := by
  simp only [complexPseudoJacobiOperator, derivative_C_mul]
  ring

theorem complexPseudoJacobiOperator_X_pow (A : ℝ) (d : ℕ) :
    complexPseudoJacobiOperator A (X^d) =
      C ((d:ℂ)*((d:ℂ)+1-2*(A:ℂ)))*X^d + C ((d:ℂ)*((d:ℂ)-1))*X^(d-2) := by
  obtain _|_|d := d
  · simp [complexPseudoJacobiOperator]
  · norm_num [complexPseudoJacobiOperator]
    simp only [map_ofNat]
    ring
  · simp only [complexPseudoJacobiOperator, derivative_X_pow, derivative_C_mul]
    rw [show d+2-1 = d+1 by omega, show d+2-2 = d by omega,
      show d+1-1 = d by omega]
    push_cast
    simp only [map_add, map_mul, map_sub, map_ofNat]
    rw [show (X:ℂ[X])^(d+2) = X^d*X^2 by rw [pow_add]]
    rw [show (X:ℂ[X])^(d+1) = X^d*X by rw [pow_succ]]
    ring

theorem complexPseudoJacobiOperator_sub (A : ℝ) (p q : ℂ[X]) :
    complexPseudoJacobiOperator A (p-q) = complexPseudoJacobiOperator A p-complexPseudoJacobiOperator A q := by
  simp only [complexPseudoJacobiOperator, derivative_sub]
  ring

theorem complexPseudoJacobiOperator_sum {ι : Type*} (A : ℝ) (t : Finset ι) (f : ι → ℂ[X]) :
    complexPseudoJacobiOperator A (∑ i ∈ t, f i) = ∑ i ∈ t, complexPseudoJacobiOperator A (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [complexPseudoJacobiOperator]
  | @insert i t hi ih => simp only [Finset.sum_insert hi, complexPseudoJacobiOperator_add, ih]

theorem complexPseudoJacobiOperator_as_sum (A : ℝ) (p : ℂ[X]) :
    complexPseudoJacobiOperator A p = ∑ i ∈ Finset.range (p.natDegree+1),
      C (p.coeff i)*complexPseudoJacobiOperator A (X^i) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [complexPseudoJacobiOperator_sum]
  exact Finset.sum_congr rfl (fun i _ => complexPseudoJacobiOperator_C_mul A _ _)

theorem natDegree_complexPseudoJacobiOperator_X_pow_le (A : ℝ) (n : ℕ) :
    (complexPseudoJacobiOperator A (X^n)).natDegree ≤ n := by
  rw [complexPseudoJacobiOperator_X_pow]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le))
    ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))))

theorem natDegree_complexPseudoJacobiOperator_le (A : ℝ) (p : ℂ[X]) :
    (complexPseudoJacobiOperator A p).natDegree ≤ p.natDegree := by
  rw [complexPseudoJacobiOperator_as_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_complexPseudoJacobiOperator_X_pow_le A i).trans
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))

theorem coeff_complexPseudoJacobiOperator_X_pow_self (A : ℝ) (n : ℕ) :
    (complexPseudoJacobiOperator A (X^n)).coeff n = (n:ℂ)*((n:ℂ)+1-2*(A:ℂ)) := by
  rw [complexPseudoJacobiOperator_X_pow, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
    coeff_C_mul]
  obtain _|_|n := n
  · simp
  · norm_num
  · rw [coeff_X_pow]
    rw [ite_eq_right (by omega : n+1+1 ≠ n+1+1-2)]
    ring

theorem coeff_complexPseudoJacobiOperator_natDegree (A : ℝ) (p : ℂ[X]) :
    (complexPseudoJacobiOperator A p).coeff p.natDegree =
      (p.natDegree:ℂ)*((p.natDegree:ℂ)+1-2*(A:ℂ))*p.leadingCoeff := by
  rw [complexPseudoJacobiOperator_as_sum, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, coeff_complexPseudoJacobiOperator_X_pow_self, coeff_natDegree]
    ring
  · intro i hi hne
    have hdeg : (complexPseudoJacobiOperator A (X^i)).natDegree < p.natDegree :=
      (natDegree_complexPseudoJacobiOperator_X_pow_le A i).trans_lt (by
        have := Finset.mem_range.mp hi
        omega)
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem natDegree_eq_of_complexPseudoJacobiOperator_eigen (A : ℝ) (n : ℕ) (p : ℂ[X])
    (hn : (n:ℝ)<A) (hd : (p.natDegree:ℝ)<A) (hp : p ≠ 0)
    (he : complexPseudoJacobiOperator A p = C ((n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*p) :
    p.natDegree = n := by
  have hc := coeff_complexPseudoJacobiOperator_natDegree A p
  rw [he, coeff_C_mul, coeff_natDegree] at hc
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have heqc : (p.natDegree:ℂ)*((p.natDegree:ℂ)+1-2*(A:ℂ)) =
      (n:ℂ)*((n:ℂ)+1-2*(A:ℂ)) := (mul_right_cancel₀ hl hc).symm
  have heq : (p.natDegree:ℝ)*((p.natDegree:ℝ)+1-2*A) =
      (n:ℝ)*((n:ℝ)+1-2*A) := by
    have h := congrArg Complex.re heqc
    simpa using h
  by_contra hne
  have hlt : p.natDegree < n ∨ n < p.natDegree := lt_or_gt_of_ne hne
  have hsecond : (p.natDegree:ℝ)+(n:ℝ)+1-2*A < 0 := by
    rcases hlt with hlt | hlt
    · have hsucc : (p.natDegree:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hlt
      linarith
    · have hsucc : (n:ℝ)+1 ≤ (p.natDegree:ℝ) := by exact_mod_cast hlt
      linarith
  have hz : ((p.natDegree:ℝ)-(n:ℝ))*((p.natDegree:ℝ)+(n:ℝ)+1-2*A)=0 := by
    nlinarith [heq]
  have heq' : (p.natDegree:ℝ)=(n:ℝ) := by
    have := (mul_eq_zero.mp hz).resolve_right (ne_of_lt hsecond)
    linarith
  exact hne (by exact_mod_cast heq')

theorem eq_of_complexPseudoJacobiOperator_eigen_of_leadingCoeff_eq
    (A : ℝ) (n : ℕ) (p q : ℂ[X]) (hn : (n:ℝ)<A)
    (hdp : (p.natDegree:ℝ)<A) (hdq : (q.natDegree:ℝ)<A)
    (hp : complexPseudoJacobiOperator A p = C ((n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*p)
    (hq : complexPseudoJacobiOperator A q = C ((n:ℂ)*((n:ℂ)+1-2*(A:ℂ)))*q)
    (hl : p.leadingCoeff=q.leadingCoeff) : p=q := by
  by_cases hp0 : p=0
  · subst p
    exact (leadingCoeff_eq_zero.mp (by simpa only [leadingCoeff_zero] using hl.symm)).symm
  by_cases hq0 : q=0
  · subst q
    exact leadingCoeff_eq_zero.mp (by simpa only [leadingCoeff_zero] using hl)
  by_contra hne
  have hr : p-q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : ((p-q).natDegree:ℝ)<A := by
    exact lt_of_le_of_lt (by exact_mod_cast natDegree_sub_le p q) (max_lt hdp hdq)
  have hdr := natDegree_eq_of_complexPseudoJacobiOperator_eigen A n (p-q) hn hdeg hr (by
    rw [complexPseudoJacobiOperator_sub, hp, hq]
    ring)
  have hdpn := natDegree_eq_of_complexPseudoJacobiOperator_eigen A n p hn hdp hp0 hp
  have hdqn := natDegree_eq_of_complexPseudoJacobiOperator_eigen A n q hn hdq hq0 hq
  have hc : (p-q).coeff n=0 := by
    rw [coeff_sub, ←hdpn, coeff_natDegree, hdpn, ←hdqn, coeff_natDegree, hl, sub_self]
  apply hr
  apply leadingCoeff_eq_zero.mp
  rw [←coeff_natDegree, hdr, hc]


theorem complexPseudoJacobiOperator_map (A : ℝ) (p : ℝ[X]) :
    complexPseudoJacobiOperator A (p.map Complex.ofRealHom) =
      (pseudoJacobiOperator A p).map Complex.ofRealHom := by
  simp [complexPseudoJacobiOperator, pseudoJacobiOperator]

theorem pseudoJacobiSourcePolynomial_eq_map (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    pseudoJacobiSourcePolynomial A n hn =
      (pseudoJacobiPolynomial A n hn).map Complex.ofRealHom := by
  apply eq_of_complexPseudoJacobiOperator_eigen_of_leadingCoeff_eq A n _ _ hn
  · rw [natDegree_pseudoJacobiSourcePolynomial]
    exact hn
  · rw [natDegree_map_eq_of_injective Complex.ofReal_injective,
      natDegree_pseudoJacobiPolynomial]
    exact hn
  · exact complexPseudoJacobiOperator_sourcePolynomial A n hn
  · rw [complexPseudoJacobiOperator_map, pseudoJacobiPolynomial_eigen]
    simp
  · rw [(monic_pseudoJacobiSourcePolynomial A n hn).leadingCoeff,
      ((monic_pseudoJacobiPolynomial A n hn).map Complex.ofRealHom).leadingCoeff]

/-- The terminating hypergeometric series in equation (14). Its denominator
parameter is positive on the algebraic domain `n < A`. -/
@[expose] def pseudoJacobiSourceFiniteHypergeometric (A : ℝ) (n : ℕ)
    (_hn : (n:ℝ)<A) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1),
    ((ascPochhammer ℂ j).eval (-(n:ℂ)) *
      (ascPochhammer ℂ j).eval ((A:ℂ)-(n:ℂ)) /
      ((ascPochhammer ℂ j).eval (2*(A:ℂ)-2*(n:ℂ)) * (j.factorial:ℂ))) * z^j

theorem pseudoJacobiSourceCoefficient_eq_zero_of_lt (A : ℝ) (n j : ℕ)
    (hn : (n:ℝ)<A) (hj : n < j) : pseudoJacobiSourceCoefficient A n j hn = 0 := by
  have hp : (ascPochhammer ℂ j).eval (-(n:ℂ)) = 0 :=
    (ascPochhammer_eval_eq_zero_iff j _).mpr ⟨n, hj, by simp⟩
  simp [pseudoJacobiSourceCoefficient, hp]

theorem pseudoJacobiSource_hypergeometric_term_eq_zero_of_lt (A : ℝ) (n j : ℕ)
    (hj : n < j) (z : ℂ) :
    ((ascPochhammer ℂ j).eval (-(n:ℂ)) *
      (ascPochhammer ℂ j).eval ((A:ℂ)-(n:ℂ)) /
      ((ascPochhammer ℂ j).eval (2*(A:ℂ)-2*(n:ℂ)) * (j.factorial:ℂ))) * z^j = 0 := by
  have hp : (ascPochhammer ℂ j).eval (-(n:ℂ)) = 0 :=
    (ascPochhammer_eval_eq_zero_iff j _).mpr ⟨n, hj, by simp⟩
  simp [hp]

theorem pseudoJacobiSource_shift_ne_zero (x : ℝ) : (x:ℂ)-Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem pseudoJacobiSource_argument_denominator_ne_zero (x : ℝ) :
    1+Complex.I*(x:ℂ) ≠ 0 := by
  have he : 1+Complex.I*(x:ℂ) = Complex.I*((x:ℂ)-Complex.I) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  exact mul_ne_zero Complex.I_ne_zero (pseudoJacobiSource_shift_ne_zero x)

theorem pseudoJacobiSource_argument (x : ℝ) :
    2/(1+Complex.I*(x:ℂ)) = (-2*Complex.I)/((x:ℂ)-Complex.I) := by
  have hx := pseudoJacobiSource_shift_ne_zero x
  have hd := pseudoJacobiSource_argument_denominator_ne_zero x
  apply (div_eq_div_iff hd hx).mpr
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Equation (14), with the terminating hypergeometric series made explicit.
No square-integrability assertion is made on the larger algebraic domain. -/
theorem pseudoJacobiSourcePolynomial_eval_eq14 (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A)
    (x : ℝ) :
    (pseudoJacobiSourcePolynomial A n hn).eval (x:ℂ) =
      ((x:ℂ)-Complex.I)^n * pseudoJacobiSourceFiniteHypergeometric A n hn
        (2/(1+Complex.I*(x:ℂ))) := by
  rw [pseudoJacobiSourcePolynomial, eval_finsetSum, pseudoJacobiSourceFiniteHypergeometric,
    Finset.mul_sum, pseudoJacobiSource_argument]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, pseudoJacobiSourceCoefficient,
    div_pow]
  have hp : ((x:ℂ)-Complex.I)^n = ((x:ℂ)-Complex.I)^(n-j)*((x:ℂ)-Complex.I)^j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hp]
  have hxj : (((x:ℂ)-Complex.I)^j) ≠ 0 := pow_ne_zero j (pseudoJacobiSource_shift_ne_zero x)
  field_simp

theorem pseudoJacobiPolynomial_eq_sourceEq14 (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A)
    (x : ℝ) :
    (Complex.ofReal ((pseudoJacobiPolynomial A n hn).eval x)) =
      ((x:ℂ)-Complex.I)^n * pseudoJacobiSourceFiniteHypergeometric A n hn
        (2/(1+Complex.I*(x:ℂ))) := by
  rw [←pseudoJacobiSourcePolynomial_eval_eq14, pseudoJacobiSourcePolynomial_eq_map]
  exact (eval_map_apply (f := Complex.ofRealHom) (p := pseudoJacobiPolynomial A n hn) x).symm

end CauchyMoments
end
