/- Real pseudo-Jacobi polynomials for arXiv:2009.04752v2. -/
module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Real pseudo-Jacobi polynomials

The finite even-power expansion gives the monic real polynomial associated with
source equations (14), (15), and (21). Its algebraic domain is `n < A`; the
stronger square-integrability restriction `n < A - 1/2` belongs to the analytic
orthogonality theorems. This file proves the differential equation and
uniqueness within the algebraic degree range, without assuming the source
hypergeometric identification.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def pseudoJacobiCoefficient (A : ℝ) (n j : ℕ)
    (_hn : (n:ℝ) < A) : ℝ :=
  (-1:ℝ)^j * (n.descFactorial (2*j):ℝ) /
    (4^j*(j.factorial:ℝ)*(ascPochhammer ℝ j).eval (A-(n:ℝ)+1/2))

@[expose] def pseudoJacobiPolynomial (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) : ℝ[X] :=
  ∑ j ∈ Finset.range (n/2+1), C (pseudoJacobiCoefficient A n j hn) * X^(n-2*j)

@[expose] def pseudoJacobiOperator (A : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (1+X^2)*p.derivative.derivative - 2*C (A-1)*X*p.derivative

theorem pseudoJacobiCoefficient_denominator_pos (A : ℝ) (n j : ℕ)
    (hn : (n:ℝ)<A) :
    0 < (4:ℝ)^j*(j.factorial:ℝ)*(ascPochhammer ℝ j).eval (A-(n:ℝ)+1/2) := by
  exact mul_pos (mul_pos (by positivity) (by exact_mod_cast Nat.factorial_pos j))
    (ascPochhammer_pos j _ (by linarith))

@[simp] theorem pseudoJacobiCoefficient_zero (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    pseudoJacobiCoefficient A n 0 hn = 1 := by
  simp [pseudoJacobiCoefficient]

theorem pseudoJacobiCoefficient_step (A : ℝ) (n j : ℕ) (hn : (n:ℝ)<A)
    (hj : 2*(j+1) ≤ n) :
    4*((j:ℝ)+1)*(A-(n:ℝ)+(j:ℝ)+1/2)*pseudoJacobiCoefficient A n (j+1) hn +
      ((n-2*j:ℕ):ℝ)*(((n-2*j:ℕ):ℝ)-1)*pseudoJacobiCoefficient A n j hn = 0 := by
  have hpoch := ne_of_gt (ascPochhammer_pos j (A-(n:ℝ)+1/2) (by linarith))
  have hfactor : A-(n:ℝ)+(j:ℝ)+1/2 ≠ 0 := by
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hfact : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hfour : (4:ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hnj : 2*j ≤ n := by omega
  have hnj1 : 1 ≤ n-2*j := by omega
  rw [pseudoJacobiCoefficient, pseudoJacobiCoefficient]
  rw [show 2*(j+1) = 2*j+1+1 by omega, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.factorial_succ, ascPochhammer_succ_eval, pow_succ, pow_succ]
  push_cast
  rw [Nat.cast_sub (by omega : 2*j+1 ≤ n), Nat.cast_sub hnj]
  push_cast
  rw [show A-(n:ℝ)+(j:ℝ)+1/2 = (A-(n:ℝ)+1/2)+(j:ℝ) by ring] at *
  have hj1 : (j:ℝ)+1 ≠ 0 := by positivity
  generalize A-(n:ℝ)+1/2 = B at *
  generalize (ascPochhammer ℝ j).eval B = P at *
  field_simp [hpoch, hfactor, hfact, hfour, hj1]
  ring

theorem pseudoJacobiOperator_add (A : ℝ) (p q : ℝ[X]) :
    pseudoJacobiOperator A (p+q) = pseudoJacobiOperator A p+pseudoJacobiOperator A q := by
  simp only [pseudoJacobiOperator, derivative_add]
  ring

theorem pseudoJacobiOperator_C_mul (A c : ℝ) (p : ℝ[X]) :
    pseudoJacobiOperator A (C c*p) = C c*pseudoJacobiOperator A p := by
  simp only [pseudoJacobiOperator, derivative_C_mul]
  ring

theorem pseudoJacobiOperator_X_pow (A : ℝ) (d : ℕ) :
    pseudoJacobiOperator A (X^d) =
      C ((d:ℝ)*((d:ℝ)+1-2*A))*X^d + C ((d:ℝ)*((d:ℝ)-1))*X^(d-2) := by
  obtain _|_|d := d
  · simp [pseudoJacobiOperator]
  · norm_num [pseudoJacobiOperator]
    simp only [map_ofNat]
    ring
  · simp only [pseudoJacobiOperator, derivative_X_pow, derivative_C_mul]
    rw [show d+2-1 = d+1 by omega, show d+2-2 = d by omega,
      show d+1-1 = d by omega]
    push_cast
    simp only [map_add, map_mul, map_sub, map_ofNat]
    rw [show (X:ℝ[X])^(d+2) = X^d*X^2 by rw [pow_add]]
    rw [show (X:ℝ[X])^(d+1) = X^d*X by rw [pow_succ]]
    ring

theorem natDegree_pseudoJacobiPolynomial_le (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    (pseudoJacobiPolynomial A n hn).natDegree ≤ n := by
  rw [pseudoJacobiPolynomial]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))

theorem coeff_pseudoJacobiPolynomial_top (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    (pseudoJacobiPolynomial A n hn).coeff n = 1 := by
  rw [pseudoJacobiPolynomial, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp only [Nat.mul_zero, Nat.sub_zero, coeff_C_mul, coeff_X_pow_self,
      pseudoJacobiCoefficient_zero, mul_one]
  · intro j hj hj0
    rw [coeff_C_mul, coeff_X_pow]
    have hjn : 2*j ≤ n := by
      have hj' : j ≤ n/2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      omega
    have he : n ≠ n-2*j := by omega
    simp only [he, ite_false, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem natDegree_pseudoJacobiPolynomial (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    (pseudoJacobiPolynomial A n hn).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_pseudoJacobiPolynomial_le A n hn)
  rw [coeff_pseudoJacobiPolynomial_top]
  norm_num

theorem monic_pseudoJacobiPolynomial (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    (pseudoJacobiPolynomial A n hn).Monic := by
  rw [Monic, leadingCoeff, natDegree_pseudoJacobiPolynomial, coeff_pseudoJacobiPolynomial_top]

theorem pseudoJacobiPolynomial_ne_zero (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    pseudoJacobiPolynomial A n hn ≠ 0 :=
  (monic_pseudoJacobiPolynomial A n hn).ne_zero

theorem pseudoJacobiPolynomial_parity (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    (pseudoJacobiPolynomial A n hn).comp (-X) =
      C ((-1:ℝ)^n)*pseudoJacobiPolynomial A n hn := by
  rw [pseudoJacobiPolynomial, sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : 2*j ≤ n := by
    have hj' : j ≤ n/2 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    omega
  have hsign : (-1:ℝ)^(n-2*j) = (-1:ℝ)^n := by
    conv_rhs => rw [show n = n-2*j+2*j by omega, pow_add, pow_mul]
    norm_num
  rw [mul_comp, C_comp, X_pow_comp, neg_pow, ← C_1, ← C_neg, ← C_pow, hsign]
  ring

theorem pseudoJacobiPartial_eigen_residual (A : ℝ) (n m : ℕ) (hn : (n:ℝ)<A)
    (hm : m ≤ n/2) :
    pseudoJacobiOperator A (∑ j ∈ Finset.range (m+1),
      C (pseudoJacobiCoefficient A n j hn)*X^(n-2*j)) -
      C ((n:ℝ)*((n:ℝ)+1-2*A)) * (∑ j ∈ Finset.range (m+1),
        C (pseudoJacobiCoefficient A n j hn)*X^(n-2*j)) =
      C (pseudoJacobiCoefficient A n m hn * ((n-2*m:ℕ):ℝ)*
        (((n-2*m:ℕ):ℝ)-1))*X^(n-2*m-2) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero,
      Nat.sub_zero, pseudoJacobiCoefficient_zero, map_one, one_mul, zero_add]
    rw [pseudoJacobiOperator_X_pow]
    ring
  | succ m ih =>
    have hm0 : m ≤ n/2 := by omega
    have hj : 2*(m+1) ≤ n := by omega
    have hdiag :
        ((n-2*(m+1):ℕ):ℝ)*(((n-2*(m+1):ℕ):ℝ)+1-2*A) -
          (n:ℝ)*((n:ℝ)+1-2*A) =
          4*((m:ℝ)+1)*(A-(n:ℝ)+(m:ℝ)+1/2) := by
      rw [Nat.cast_sub hj]
      push_cast
      ring
    have hc : pseudoJacobiCoefficient A n m hn * ((n-2*m:ℕ):ℝ) *
          (((n-2*m:ℕ):ℝ)-1) + pseudoJacobiCoefficient A n (m+1) hn *
          (((n-2*(m+1):ℕ):ℝ)*(((n-2*(m+1):ℕ):ℝ)+1-2*A) -
            (n:ℝ)*((n:ℝ)+1-2*A)) = 0 := by
      rw [hdiag]
      nlinarith [pseudoJacobiCoefficient_step A n m hn hj]
    have hcp : C (pseudoJacobiCoefficient A n m hn * ((n-2*m:ℕ):ℝ) *
          (((n-2*m:ℕ):ℝ)-1)) + C (pseudoJacobiCoefficient A n (m+1) hn) *
          (C (((n-2*(m+1):ℕ):ℝ)*(((n-2*(m+1):ℕ):ℝ)+1-2*A)) -
            C ((n:ℝ)*((n:ℝ)+1-2*A))) = (0:ℝ[X]) := by
      rw [←map_sub, ←map_mul, ←map_add, hc, map_zero]
    have hi := (sub_eq_iff_eq_add).mp (ih hm0)
    rw [Finset.sum_range_succ, pseudoJacobiOperator_add,
      pseudoJacobiOperator_C_mul, pseudoJacobiOperator_X_pow, hi]
    rw [show n-2*m-2 = n-2*(m+1) by omega]
    calc
      _ = (C (pseudoJacobiCoefficient A n m hn * ((n-2*m:ℕ):ℝ) *
          (((n-2*m:ℕ):ℝ)-1)) + C (pseudoJacobiCoefficient A n (m+1) hn) *
          (C (((n-2*(m+1):ℕ):ℝ)*(((n-2*(m+1):ℕ):ℝ)+1-2*A)) -
            C ((n:ℝ)*((n:ℝ)+1-2*A)))) * X^(n-2*(m+1)) +
          C (pseudoJacobiCoefficient A n (m+1) hn * ((n-2*(m+1):ℕ):ℝ) *
          (((n-2*(m+1):ℕ):ℝ)-1))*X^(n-2*(m+1)-2) := by
            simp only [map_mul]
            ring
      _ = _ := by rw [hcp]; simp

theorem pseudoJacobiPolynomial_eigen (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    pseudoJacobiOperator A (pseudoJacobiPolynomial A n hn) =
      C ((n:ℝ)*((n:ℝ)+1-2*A))*pseudoJacobiPolynomial A n hn := by
  apply sub_eq_zero.mp
  rw [pseudoJacobiPolynomial, pseudoJacobiPartial_eigen_residual A n (n/2) hn (le_refl _)]
  have hd : n-2*(n/2) = 0 ∨ n-2*(n/2) = 1 := by omega
  rcases hd with hd | hd <;> simp [hd]


theorem pseudoJacobiOperator_sub (A : ℝ) (p q : ℝ[X]) :
    pseudoJacobiOperator A (p-q) = pseudoJacobiOperator A p-pseudoJacobiOperator A q := by
  simp only [pseudoJacobiOperator, derivative_sub]
  ring

theorem pseudoJacobiOperator_sum {ι : Type*} (A : ℝ) (t : Finset ι) (f : ι → ℝ[X]) :
    pseudoJacobiOperator A (∑ i ∈ t, f i) = ∑ i ∈ t, pseudoJacobiOperator A (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [pseudoJacobiOperator]
  | @insert i t hi ih => simp only [Finset.sum_insert hi, pseudoJacobiOperator_add, ih]

theorem pseudoJacobiOperator_as_sum (A : ℝ) (p : ℝ[X]) :
    pseudoJacobiOperator A p = ∑ i ∈ Finset.range (p.natDegree+1),
      C (p.coeff i)*pseudoJacobiOperator A (X^i) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [pseudoJacobiOperator_sum]
  exact Finset.sum_congr rfl (fun i _ => pseudoJacobiOperator_C_mul A _ _)

theorem natDegree_pseudoJacobiOperator_X_pow_le (A : ℝ) (n : ℕ) :
    (pseudoJacobiOperator A (X^n)).natDegree ≤ n := by
  rw [pseudoJacobiOperator_X_pow]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le))
    ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))))

theorem natDegree_pseudoJacobiOperator_le (A : ℝ) (p : ℝ[X]) :
    (pseudoJacobiOperator A p).natDegree ≤ p.natDegree := by
  rw [pseudoJacobiOperator_as_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_pseudoJacobiOperator_X_pow_le A i).trans
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))

theorem coeff_pseudoJacobiOperator_X_pow_self (A : ℝ) (n : ℕ) :
    (pseudoJacobiOperator A (X^n)).coeff n = (n:ℝ)*((n:ℝ)+1-2*A) := by
  rw [pseudoJacobiOperator_X_pow, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
    coeff_C_mul]
  obtain _|_|n := n
  · simp
  · norm_num
  · rw [coeff_X_pow]
    rw [ite_eq_right (by omega : n+1+1 ≠ n+1+1-2)]
    ring

theorem coeff_pseudoJacobiOperator_natDegree (A : ℝ) (p : ℝ[X]) :
    (pseudoJacobiOperator A p).coeff p.natDegree =
      (p.natDegree:ℝ)*((p.natDegree:ℝ)+1-2*A)*p.leadingCoeff := by
  rw [pseudoJacobiOperator_as_sum, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, coeff_pseudoJacobiOperator_X_pow_self, coeff_natDegree]
    ring
  · intro i hi hne
    have hdeg : (pseudoJacobiOperator A (X^i)).natDegree < p.natDegree :=
      (natDegree_pseudoJacobiOperator_X_pow_le A i).trans_lt (by
        have := Finset.mem_range.mp hi
        omega)
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem natDegree_eq_of_pseudoJacobiOperator_eigen (A : ℝ) (n : ℕ) (p : ℝ[X])
    (hn : (n:ℝ)<A) (hd : (p.natDegree:ℝ)<A) (hp : p ≠ 0)
    (he : pseudoJacobiOperator A p = C ((n:ℝ)*((n:ℝ)+1-2*A))*p) :
    p.natDegree = n := by
  have hc := coeff_pseudoJacobiOperator_natDegree A p
  rw [he, coeff_C_mul, coeff_natDegree] at hc
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have heq : (p.natDegree:ℝ)*((p.natDegree:ℝ)+1-2*A) =
      (n:ℝ)*((n:ℝ)+1-2*A) := (mul_right_cancel₀ hl hc).symm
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

theorem eq_of_pseudoJacobiOperator_eigen_of_leadingCoeff_eq
    (A : ℝ) (n : ℕ) (p q : ℝ[X]) (hn : (n:ℝ)<A)
    (hdp : (p.natDegree:ℝ)<A) (hdq : (q.natDegree:ℝ)<A)
    (hp : pseudoJacobiOperator A p = C ((n:ℝ)*((n:ℝ)+1-2*A))*p)
    (hq : pseudoJacobiOperator A q = C ((n:ℝ)*((n:ℝ)+1-2*A))*q)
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
  have hdr := natDegree_eq_of_pseudoJacobiOperator_eigen A n (p-q) hn hdeg hr (by
    rw [pseudoJacobiOperator_sub, hp, hq]
    ring)
  have hdpn := natDegree_eq_of_pseudoJacobiOperator_eigen A n p hn hdp hp0 hp
  have hdqn := natDegree_eq_of_pseudoJacobiOperator_eigen A n q hn hdq hq0 hq
  have hc : (p-q).coeff n=0 := by
    rw [coeff_sub, ←hdpn, coeff_natDegree, hdpn, ←hdqn, coeff_natDegree, hl, sub_self]
  apply hr
  apply leadingCoeff_eq_zero.mp
  rw [←coeff_natDegree, hdr, hc]

theorem eq_C_mul_pseudoJacobiPolynomial_of_eigen (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A)
    (p : ℝ[X]) (hd : (p.natDegree:ℝ)<A)
    (hp : pseudoJacobiOperator A p = C ((n:ℝ)*((n:ℝ)+1-2*A))*p) :
    p = C p.leadingCoeff*pseudoJacobiPolynomial A n hn := by
  apply eq_of_pseudoJacobiOperator_eigen_of_leadingCoeff_eq A n p _ hn hd
  · have hle : (C p.leadingCoeff*pseudoJacobiPolynomial A n hn).natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans (natDegree_pseudoJacobiPolynomial_le A n hn)
    exact lt_of_le_of_lt (by exact_mod_cast hle) hn
  · exact hp
  · rw [pseudoJacobiOperator_C_mul, pseudoJacobiPolynomial_eigen]
    ring
  · rw [leadingCoeff_mul, leadingCoeff_C, (monic_pseudoJacobiPolynomial A n hn).leadingCoeff,
      mul_one]


theorem coeff_pseudoJacobiPolynomial_even (A : ℝ) (n j : ℕ) (hn : (n:ℝ)<A)
    (hj : j ≤ n/2) :
    (pseudoJacobiPolynomial A n hn).coeff (n-2*j) = pseudoJacobiCoefficient A n j hn := by
  rw [pseudoJacobiPolynomial, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro k hk hkj
    have hkn : 2*k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hjn : 2*j ≤ n := by omega
    rw [coeff_C_mul, coeff_X_pow]
    rw [ite_eq_right (by omega : n-2*j ≠ n-2*k), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

@[simp] theorem pseudoJacobiPolynomial_zero (A : ℝ) (hn : (0:ℝ)<A) :
    pseudoJacobiPolynomial A 0 (by simpa using hn) = 1 := by
  simp [pseudoJacobiPolynomial]

@[simp] theorem pseudoJacobiPolynomial_one (A : ℝ) (hn : (1:ℝ)<A) :
    pseudoJacobiPolynomial A 1 (by simpa using hn) = X := by
  simp [pseudoJacobiPolynomial]

end CauchyMoments
end
