/- Finite pseudo-Jacobi kernel and the polynomial in the squared variable. -/
module
public import CauchyMoments.PseudoJacobiNorm
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The finite pseudo-Jacobi kernel and its moment polynomial

The kernel is the finite sum of squared monic polynomials divided by their
actual Cauchy squared norms. Its weight gives a positive integrable function
of mass `N`. This file makes no assertion that the function is the marginal
of the eigenvalue ensemble; that requires the determinant integral theorem.
The even polynomial `(1 + X^2) K` factors as a polynomial of `X^2` of degree
`N`, providing the source positive-integrand polynomial for the next step.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

theorem pseudoJacobiFinite_admissible (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) :
    (j.val:ℝ)<s+(N:ℝ) := by
  have hj : (j.val:ℝ)<(N:ℝ) := by exact_mod_cast j.isLt
  linarith

theorem pseudoJacobiFinite_L2 (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) :
    (j.val:ℝ)<s+(N:ℝ)-1/2 := by
  have hj : (j.val:ℝ)+1≤(N:ℝ) := by exact_mod_cast j.isLt
  linarith

@[expose] def pseudoJacobiFinitePolynomial (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) : ℝ[X] :=
  pseudoJacobiPolynomial (s+(N:ℝ)) j.val (pseudoJacobiFinite_admissible s N hs j)

@[expose] def pseudoJacobiFiniteNorm (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) : ℝ :=
  pseudoJacobiNorm (s+(N:ℝ)) j.val (pseudoJacobiFinite_L2 s N hs j)

@[expose] def pseudoJacobiKernelPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ[X] :=
  ∑ j : Fin N, C ((pseudoJacobiFiniteNorm s N hs j)⁻¹)*
    (pseudoJacobiFinitePolynomial s N hs j)^2

@[expose] def pseudoJacobiKernelDensity (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) : ℝ :=
  (pseudoJacobiKernelPolynomial s N hs).eval x*cauchyWeight (s+(N:ℝ)) x

theorem pseudoJacobiFiniteNorm_pos (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) :
    0<pseudoJacobiFiniteNorm s N hs j :=
  pseudoJacobiNorm_pos _ _ (pseudoJacobiFinite_L2 s N hs j)

theorem natDegree_pseudoJacobiFinitePolynomial (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) :
    (pseudoJacobiFinitePolynomial s N hs j).natDegree=j.val :=
  natDegree_pseudoJacobiPolynomial _ _ _

theorem monic_pseudoJacobiFinitePolynomial (s : ℝ) (N : ℕ) (hs : 0<s) (j : Fin N) :
    (pseudoJacobiFinitePolynomial s N hs j).Monic := monic_pseudoJacobiPolynomial _ _ _

theorem natDegree_pseudoJacobiKernelPolynomial_le (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiKernelPolynomial s N hs).natDegree≤2*(N-1) := by
  unfold pseudoJacobiKernelPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow, natDegree_pseudoJacobiFinitePolynomial]
  omega

theorem coeff_pseudoJacobiKernelPolynomial_top (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiKernelPolynomial s N hs).coeff (2*(N-1)) =
      (pseudoJacobiFiniteNorm s N hs ⟨N-1, by omega⟩)⁻¹ := by
  unfold pseudoJacobiKernelPolynomial
  rw [finsetSum_coeff, Finset.sum_eq_single ⟨N-1, by omega⟩]
  · rw [coeff_C_mul]
    have hm := (monic_pseudoJacobiFinitePolynomial s N hs ⟨N-1, by omega⟩).pow 2
    have hd : ((pseudoJacobiFinitePolynomial s N hs ⟨N-1, by omega⟩)^2).natDegree=
        2*(N-1) := by rw [natDegree_pow, natDegree_pseudoJacobiFinitePolynomial]
    rw [←hd, coeff_natDegree, hm.leadingCoeff, mul_one]
  · intro j _ hne
    have hj : j.val<N-1 := by
      have := j.isLt
      have hval : j.val≠N-1 := by intro h; apply hne; exact Fin.ext h
      omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [natDegree_pow, natDegree_pseudoJacobiFinitePolynomial]
    omega
  · simp

theorem natDegree_pseudoJacobiKernelPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiKernelPolynomial s N hs).natDegree=2*(N-1) := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_pseudoJacobiKernelPolynomial_le s N hs)
  rw [coeff_pseudoJacobiKernelPolynomial_top s N hs hN]
  exact inv_ne_zero (pseudoJacobiFiniteNorm_pos s N hs _).ne'

theorem pseudoJacobiKernelPolynomial_parity (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiKernelPolynomial s N hs).comp (-X)=pseudoJacobiKernelPolynomial s N hs := by
  unfold pseudoJacobiKernelPolynomial
  rw [sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comp, C_comp, pow_comp]
  unfold pseudoJacobiFinitePolynomial
  rw [pseudoJacobiPolynomial_parity, mul_pow, ←map_pow]
  have hsign : ((-1:ℝ)^j.val)^2=1 := by
    rw [←pow_mul, Nat.mul_comm j.val 2, pow_mul]
    norm_num
  rw [hsign, map_one, one_mul]


theorem pseudoJacobiKernelPolynomial_eval_nonneg (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) :
    0≤(pseudoJacobiKernelPolynomial s N hs).eval x := by
  unfold pseudoJacobiKernelPolynomial
  rw [eval_finsetSum]
  apply Finset.sum_nonneg
  intro j _
  rw [eval_mul, eval_C, eval_pow]
  exact mul_nonneg (inv_pos.mpr (pseudoJacobiFiniteNorm_pos s N hs j)).le (sq_nonneg _)

theorem pseudoJacobiKernelPolynomial_eval_pos (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (x : ℝ) : 0<(pseudoJacobiKernelPolynomial s N hs).eval x := by
  unfold pseudoJacobiKernelPolynomial
  rw [eval_finsetSum]
  apply Finset.sum_pos'
  · intro j _
    rw [eval_mul, eval_C, eval_pow]
    exact mul_nonneg (inv_pos.mpr (pseudoJacobiFiniteNorm_pos s N hs j)).le (sq_nonneg _)
  · refine ⟨⟨0,hN⟩, Finset.mem_univ _, ?_⟩
    rw [eval_mul, eval_C, eval_pow]
    have hp : pseudoJacobiFinitePolynomial s N hs ⟨0,hN⟩=1 := by
      unfold pseudoJacobiFinitePolynomial
      exact pseudoJacobiPolynomial_zero _ (by have := pseudoJacobiFinite_admissible s N hs ⟨0,hN⟩; simpa using this)
    rw [hp, eval_one, one_pow, mul_one]
    exact inv_pos.mpr (pseudoJacobiFiniteNorm_pos s N hs _)

theorem pseudoJacobiKernelDensity_nonneg (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) :
    0≤pseudoJacobiKernelDensity s N hs x :=
  mul_nonneg (pseudoJacobiKernelPolynomial_eval_nonneg s N hs x) (cauchyWeight_pos _ _).le

theorem pseudoJacobiKernelDensity_pos (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) (x : ℝ) :
    0<pseudoJacobiKernelDensity s N hs x :=
  mul_pos (pseudoJacobiKernelPolynomial_eval_pos s N hs hN x) (cauchyWeight_pos _ _)

theorem integrable_pseudoJacobiKernelDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    Integrable (pseudoJacobiKernelDensity s N hs) := by
  by_cases hN : N=0
  · subst N
    have hzero : pseudoJacobiKernelPolynomial s 0 hs=0 := by
      exact Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    change Integrable (fun x : ℝ => (pseudoJacobiKernelPolynomial s 0 hs).eval x*
      cauchyWeight (s+((0:ℕ):ℝ)) x)
    simpa only [hzero, eval_zero, zero_mul] using (integrable_zero ℝ ℝ volume : Integrable (fun _ : ℝ => (0:ℝ)))
  apply integrable_cauchyPolynomial
  have hd : ((pseudoJacobiKernelPolynomial s N hs).natDegree:ℝ)≤
      (2:ℝ)*((N:ℝ)-1) := by
    have hc := natDegree_pseudoJacobiKernelPolynomial_le s N hs
    have hN1 : 1≤N := by omega
    have hcast : ((2*(N-1):ℕ):ℝ) = (2:ℝ)*((N:ℝ)-1) := by
      rw [Nat.cast_mul, Nat.cast_sub hN1]; norm_num
    rw [←hcast]
    exact_mod_cast hc
  linarith

theorem integral_pseudoJacobiKernelDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    (∫ x : ℝ, pseudoJacobiKernelDensity s N hs x)=(N:ℝ) := by
  have hi (j : Fin N) : Integrable (fun x : ℝ =>
      (C ((pseudoJacobiFiniteNorm s N hs j)⁻¹)*
        (pseudoJacobiFinitePolynomial s N hs j)^2).eval x*cauchyWeight (s+(N:ℝ)) x) := by
    have h := integrable_pseudoJacobiSquare _ j.val
      (pseudoJacobiFinite_admissible s N hs j) (pseudoJacobiFinite_L2 s N hs j)
    simpa only [pseudoJacobiFinitePolynomial, eval_mul, eval_C, pow_two, mul_assoc] using
      h.const_mul ((pseudoJacobiFiniteNorm s N hs j)⁻¹)
  unfold pseudoJacobiKernelDensity pseudoJacobiKernelPolynomial
  simp_rw [eval_finsetSum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  have hval (j : Fin N) : (∫ x : ℝ,
      (C ((pseudoJacobiFiniteNorm s N hs j)⁻¹)*
        (pseudoJacobiFinitePolynomial s N hs j)^2).eval x*cauchyWeight (s+(N:ℝ)) x)=1 := by
    change cauchyPolynomialIntegral _ _=1
    rw [cauchyPolynomialIntegral_C_mul]
    rw [pow_two]
    change (pseudoJacobiFiniteNorm s N hs j)⁻¹*pseudoJacobiFiniteNorm s N hs j=1
    exact inv_mul_cancel₀ (pseudoJacobiFiniteNorm_pos s N hs j).ne'
  simp_rw [hval]
  simp


@[expose] def pseudoJacobiMomentPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ[X] :=
  (1+X^2)*pseudoJacobiKernelPolynomial s N hs

theorem pseudoJacobiMomentPolynomial_parity (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiMomentPolynomial s N hs).comp (-X)=pseudoJacobiMomentPolynomial s N hs := by
  unfold pseudoJacobiMomentPolynomial
  rw [mul_comp, pseudoJacobiKernelPolynomial_parity]
  congr 1
  simp

theorem natDegree_pseudoJacobiMomentPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiMomentPolynomial s N hs).natDegree=2*N := by
  unfold pseudoJacobiMomentPolynomial
  rw [natDegree_mul, natDegree_pseudoJacobiKernelPolynomial s N hs hN]
  · have hd : (1+(X:ℝ[X])^2).natDegree=2 := by compute_degree!
    rw [hd]
    omega
  · exact (by intro h; have hc := congrArg (fun p : ℝ[X] => p.coeff 2) h; norm_num [coeff_one] at hc)
  · intro h
    have hc := coeff_pseudoJacobiKernelPolynomial_top s N hs hN
    rw [h, coeff_zero] at hc
    exact (inv_ne_zero (pseudoJacobiFiniteNorm_pos s N hs _).ne') hc.symm

theorem pseudoJacobiMomentPolynomial_eval_pos (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (x : ℝ) : 0<(pseudoJacobiMomentPolynomial s N hs).eval x := by
  rw [pseudoJacobiMomentPolynomial, eval_mul]
  apply mul_pos _ (pseudoJacobiKernelPolynomial_eval_pos s N hs hN x)
  simp only [eval_add, eval_one, eval_pow, eval_X]
  positivity

@[expose] def pseudoJacobiQuadraticMomentPolynomial (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ[X] :=
  (pseudoJacobiMomentPolynomial s N hs).contract 2

private theorem expand_two_contract_of_comp_neg_X (p : ℝ[X]) (hp : p.comp (-X)=p) :
    (p.contract 2).comp (X^2)=p := by
  rw [←expand_eq_comp_X_pow]
  ext n
  rw [coeff_expand (by omega : 0<2)]
  by_cases hn : 2∣n
  · rw [ite_eq_left hn, coeff_contract (by omega : 2≠0), Nat.div_mul_cancel hn]
  · rw [ite_eq_right hn]
    have hc := congrArg (fun q : ℝ[X] => q.coeff n) hp
    have he : (p.comp (-X)).coeff n=p.coeff n*(-1:ℝ)^n := by
      rw [show (-X:ℝ[X])=C (-1:ℝ)*X by simp, comp_C_mul_X_coeff]
    rw [he] at hc
    have hodd : Odd n := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using hn)
    rw [hodd.neg_one_pow] at hc
    linarith

theorem pseudoJacobiQuadraticMomentPolynomial_comp (s : ℝ) (N : ℕ) (hs : 0<s) :
    (pseudoJacobiQuadraticMomentPolynomial s N hs).comp (X^2)=
      pseudoJacobiMomentPolynomial s N hs :=
  expand_two_contract_of_comp_neg_X _ (pseudoJacobiMomentPolynomial_parity s N hs)

theorem natDegree_pseudoJacobiQuadraticMomentPolynomial (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiQuadraticMomentPolynomial s N hs).natDegree=N := by
  have hd := congrArg Polynomial.natDegree (pseudoJacobiQuadraticMomentPolynomial_comp s N hs)
  rw [←expand_eq_comp_X_pow, natDegree_expand,
    natDegree_pseudoJacobiMomentPolynomial s N hs hN] at hd
  omega

theorem pseudoJacobiQuadraticMomentPolynomial_eval_square_pos (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) (x : ℝ) :
    0<(pseudoJacobiQuadraticMomentPolynomial s N hs).eval (x^2) := by
  have he := congrArg (fun p : ℝ[X] => p.eval x)
    (pseudoJacobiQuadraticMomentPolynomial_comp s N hs)
  rw [eval_comp, eval_pow, eval_X] at he
  rw [he]
  exact pseudoJacobiMomentPolynomial_eval_pos s N hs hN x

end CauchyMoments
end
