/- Polynomial uniqueness for equation (35) of arXiv:2009.04752v2. -/
module

public import CauchyMoments.DifferenceOperator
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial uniqueness for the Cauchy moment difference equation

The top coefficient is computed first on monomials and then on any polynomial.
Its unique admissible zero forces degree N-1. Cancelling the leading
coefficient proves uniqueness up to a scalar, including the zero solution.
This is the global algebraic core behind Lemma 4.2, with no extra premises.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

private theorem differenceOperator_one (s : ℝ) (N : ℕ) :
    differenceOperator s N 1 = C (8*s+4-4*(N:ℝ)*((N:ℝ)+2*s)) := by
  simp only [differenceOperator, one_comp, mul_one, map_add, map_sub, map_mul, map_ofNat]
  ring

private theorem differenceOperator_X (s : ℝ) (N : ℕ) :
    differenceOperator s N X =
    C (16*s+16-4*(N:ℝ)*((N:ℝ)+2*s)) * X + C (8*s+12) := by
  simp only [differenceOperator, X_comp, map_add, map_sub, map_mul, map_ofNat]
  ring

theorem natDegree_differenceOperator_X_pow_le (s : ℝ) (N n : ℕ) :
    (differenceOperator s N (X^n)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  obtain _ | _ | m := m
  · omega
  · have hn : n = 0 := by omega
    rw [hn, pow_zero, differenceOperator_one]
    exact coeff_C_succ
  · rw [coeff_operator_X_pow]
    by_cases hn : n = m
    · subst n
      norm_num [Nat.choose_eq_zero_of_lt (by omega : m < m+2)]
    · by_cases hn1 : n = m+1
      · subst n
        simp only [Nat.choose_succ_self_right, Nat.choose_self, Nat.choose_succ_self,
          Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_left, Nat.sub_self,
          pow_one, pow_zero, mul_one, neg_mul, one_mul]
        simp only [show ¬m = m+1 by omega, show ¬m+2 = m+1 by omega, ite_false, ite_true]
        ring
      · have hnm : n < m := by omega
        simp [Nat.choose_eq_zero_of_lt hnm,
          Nat.choose_eq_zero_of_lt (by omega : n < m+1),
          Nat.choose_eq_zero_of_lt (by omega : n < m+2),
          show m ≠ n by omega, show m+1 ≠ n by omega, show m+2 ≠ n by omega]

theorem coeff_differenceOperator_X_pow_self (s : ℝ) (N n : ℕ) :
    (differenceOperator s N (X^n)).coeff n =
    4*((n:ℝ)-(N:ℝ)+1)*((n:ℝ)+(N:ℝ)+2*s+1) := by
  obtain _ | _ | n := n
  · simp only [pow_zero, differenceOperator_one, coeff_C_zero, Nat.cast_zero]
    ring
  · simp only [Nat.zero_add, pow_one]
    rw [differenceOperator_X]
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
    push_cast
    ring
  · rw [coeff_operator_X_pow]
    have hc : ((n+2).choose n : ℝ) = ((n:ℝ)+2)*((n:ℝ)+1)/2 := by
      have hn : (n+2).choose n = (n+2).choose 2 := by
        simpa using Nat.choose_symm (by omega : 2 ≤ n+2)
      rw [hn, Nat.cast_choose_two]
      push_cast
      ring
    rw [show n+2-n = 2 by omega, show n+2-(n+1) = 1 by omega]
    simp only [hc, Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_add, Nat.cast_one,
      pow_one, pow_two, mul_one]
    simp only [show ¬n = n+2 by omega, show ¬n+1 = n+2 by omega, ite_false, ite_true,
      mul_zero, sub_zero]
    ring


theorem differenceOperator_sum {ι : Type*} (s : ℝ) (N : ℕ)
    (t : Finset ι) (f : ι → ℝ[X]) :
    differenceOperator s N (∑ i ∈ t, f i) = ∑ i ∈ t, differenceOperator s N (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, differenceOperator_zero]
  | @insert i t hi ih => simp only [Finset.sum_insert hi, differenceOperator_add, ih]

theorem differenceOperator_as_sum (s : ℝ) (N : ℕ) (p : ℝ[X]) :
    differenceOperator s N p = ∑ i ∈ Finset.range (p.natDegree+1),
      C (p.coeff i) * differenceOperator s N (X^i) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [differenceOperator_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact differenceOperator_C_mul s N _ _

theorem natDegree_differenceOperator_le (s : ℝ) (N : ℕ) (p : ℝ[X]) :
    (differenceOperator s N p).natDegree ≤ p.natDegree := by
  rw [differenceOperator_as_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_differenceOperator_X_pow_le s N i).trans
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))

theorem coeff_differenceOperator_natDegree (s : ℝ) (N : ℕ) (p : ℝ[X]) :
    (differenceOperator s N p).coeff p.natDegree =
      4*((p.natDegree:ℝ)-(N:ℝ)+1)*((p.natDegree:ℝ)+(N:ℝ)+2*s+1)*p.leadingCoeff := by
  rw [differenceOperator_as_sum, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, coeff_differenceOperator_X_pow_self, coeff_natDegree]
    ring
  · intro i hi hne
    have hdeg : (differenceOperator s N (X^i)).natDegree < p.natDegree :=
      (natDegree_differenceOperator_X_pow_le s N i).trans_lt (by
        have := Finset.mem_range.mp hi
        omega)
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem natDegree_eq_of_differenceOperator_eq_zero (s : ℝ) (N : ℕ) (p : ℝ[X])
    (hs : 0 < s) (hN : 0 < N) (hp : p ≠ 0) (h : differenceOperator s N p = 0) :
    p.natDegree = N-1 := by
  have hc := coeff_differenceOperator_natDegree s N p
  rw [h, coeff_zero] at hc
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hr : 0 < (p.natDegree:ℝ)+(N:ℝ)+2*s+1 := by positivity
  have hz : (p.natDegree:ℝ)-(N:ℝ)+1 = 0 := by
    have hprod := (mul_eq_zero.mp hc.symm).resolve_right hl
    have hprod := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hr)
    exact (mul_eq_zero.mp hprod).resolve_left (by norm_num)
  have heq : p.natDegree+1 = N := by exact_mod_cast (show (p.natDegree:ℝ)+1 = (N:ℝ) by linarith)
  omega

theorem eq_of_differenceOperator_eq_zero_of_leadingCoeff_eq
    (s : ℝ) (N : ℕ) (p q : ℝ[X]) (hs : 0 < s) (hN : 0 < N)
    (hp : differenceOperator s N p = 0) (hq : differenceOperator s N q = 0)
    (hl : p.leadingCoeff = q.leadingCoeff) : p = q := by
  by_cases hp0 : p = 0
  · subst p
    exact (leadingCoeff_eq_zero.mp (by simpa only [leadingCoeff_zero] using hl.symm)).symm
  by_cases hq0 : q = 0
  · subst q
    exact leadingCoeff_eq_zero.mp (by simpa only [leadingCoeff_zero] using hl)
  by_contra hne
  have hr : p-q ≠ 0 := sub_ne_zero.mpr hne
  have hdr : (p-q).natDegree = N-1 :=
    natDegree_eq_of_differenceOperator_eq_zero s N (p-q) hs hN hr (by
      rw [differenceOperator_sub, hp, hq, sub_self])
  have hdp := natDegree_eq_of_differenceOperator_eq_zero s N p hs hN hp0 hp
  have hdq := natDegree_eq_of_differenceOperator_eq_zero s N q hs hN hq0 hq
  have hc : (p-q).coeff (N-1) = 0 := by
    rw [coeff_sub, ← hdp, coeff_natDegree, hdp, ← hdq, coeff_natDegree, hl, sub_self]
  apply hr
  apply leadingCoeff_eq_zero.mp
  rw [← coeff_natDegree, hdr, hc]

theorem differenceOperator_smul (s : ℝ) (N : ℕ) (c : ℝ) (p : ℝ[X]) :
    differenceOperator s N (c • p) = c • differenceOperator s N p := by
  simpa only [smul_eq_C_mul] using differenceOperator_C_mul s N c p

theorem exists_eq_smul_of_differenceOperator_eq_zero
    (s : ℝ) (N : ℕ) (p q : ℝ[X]) (hs : 0 < s) (hN : 0 < N)
    (hp : differenceOperator s N p = 0) (hq : differenceOperator s N q = 0)
    (hq0 : q ≠ 0) : ∃ c : ℝ, p = c • q := by
  refine ⟨p.leadingCoeff / q.leadingCoeff, ?_⟩
  apply eq_of_differenceOperator_eq_zero_of_leadingCoeff_eq s N p _ hs hN hp
  · rw [differenceOperator_smul, hq, smul_zero]
  · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq0)]

end CauchyMoments
end
