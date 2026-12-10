module
public import CauchyMoments.CauchyEigenvalueEnsemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal finite Cauchy kernel on the full real ensemble range s > -1/2. -/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

theorem generalizedCauchyFinite_L2 (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) :
    (j.val:ℝ)<s+(N:ℝ)-1/2 := by
  have hj : (j.val:ℝ)+1≤(N:ℝ) := by exact_mod_cast j.isLt
  linarith

theorem generalizedCauchyFinite_admissible (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) :
    (j.val:ℝ)<s+(N:ℝ) := by
  have h := generalizedCauchyFinite_L2 s N hs j
  linarith

@[expose] def generalizedCauchyFinitePolynomial (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) : ℝ[X] :=
  pseudoJacobiPolynomial (s+(N:ℝ)) j.val (generalizedCauchyFinite_admissible s N hs j)

@[expose] def generalizedCauchyFiniteNorm (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) : ℝ :=
  pseudoJacobiNorm (s+(N:ℝ)) j.val (generalizedCauchyFinite_L2 s N hs j)

@[expose] def generalizedCauchyKernelPolynomial (s : ℝ) (N : ℕ) (hs : -1/2<s) : ℝ[X] :=
  ∑ j : Fin N,C ((generalizedCauchyFiniteNorm s N hs j)⁻¹)*
    (generalizedCauchyFinitePolynomial s N hs j)^2

@[expose] def generalizedCauchyOnePointDensity (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) : ℝ :=
  (generalizedCauchyKernelPolynomial s N hs).eval x*cauchyWeight (s+(N:ℝ)) x

theorem generalizedCauchyFiniteNorm_pos (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) :
    0<generalizedCauchyFiniteNorm s N hs j := pseudoJacobiNorm_pos _ _ _

theorem generalizedCauchyKernelPolynomial_eq_positive (s : ℝ) (N : ℕ) (hs : 0<s) :
    generalizedCauchyKernelPolynomial s N (by linarith)=pseudoJacobiKernelPolynomial s N hs := rfl

theorem generalizedCauchyOnePointDensity_eq_positive (s : ℝ) (N : ℕ) (hs : 0<s) :
    generalizedCauchyOnePointDensity s N (by linarith)=pseudoJacobiKernelDensity s N hs := rfl

theorem natDegree_generalizedCauchyFinitePolynomial (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) :
    (generalizedCauchyFinitePolynomial s N hs j).natDegree=j.val :=
  natDegree_pseudoJacobiPolynomial _ _ _

theorem monic_generalizedCauchyFinitePolynomial (s : ℝ) (N : ℕ) (hs : -1/2<s) (j : Fin N) :
    (generalizedCauchyFinitePolynomial s N hs j).Monic := monic_pseudoJacobiPolynomial _ _ _

theorem natDegree_generalizedCauchyKernelPolynomial_le (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    (generalizedCauchyKernelPolynomial s N hs).natDegree≤2*(N-1) := by
  unfold generalizedCauchyKernelPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow, natDegree_generalizedCauchyFinitePolynomial]
  omega

theorem generalizedCauchyKernelPolynomial_eval_nonneg (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) :
    0≤(generalizedCauchyKernelPolynomial s N hs).eval x := by
  unfold generalizedCauchyKernelPolynomial
  rw [eval_finsetSum]
  apply Finset.sum_nonneg
  intro j _
  rw [eval_mul, eval_C, eval_pow]
  exact mul_nonneg (inv_pos.mpr (generalizedCauchyFiniteNorm_pos s N hs j)).le (sq_nonneg _)

theorem generalizedCauchyKernelPolynomial_eval_pos (s : ℝ) (N : ℕ) (hs : -1/2<s)
    (hN : 0<N) (x : ℝ) : 0<(generalizedCauchyKernelPolynomial s N hs).eval x := by
  unfold generalizedCauchyKernelPolynomial
  rw [eval_finsetSum]
  apply Finset.sum_pos'
  · intro j _
    rw [eval_mul, eval_C, eval_pow]
    exact mul_nonneg (inv_pos.mpr (generalizedCauchyFiniteNorm_pos s N hs j)).le (sq_nonneg _)
  · refine ⟨⟨0,hN⟩, Finset.mem_univ _, ?_⟩
    rw [eval_mul, eval_C, eval_pow]
    have hp : generalizedCauchyFinitePolynomial s N hs ⟨0,hN⟩=1 := by
      unfold generalizedCauchyFinitePolynomial
      exact pseudoJacobiPolynomial_zero _ (by have := generalizedCauchyFinite_admissible s N hs ⟨0,hN⟩; simpa using this)
    rw [hp, eval_one, one_pow, mul_one]
    exact inv_pos.mpr (generalizedCauchyFiniteNorm_pos s N hs _)

theorem generalizedCauchyOnePointDensity_nonneg (s : ℝ) (N : ℕ) (hs : -1/2<s) (x : ℝ) :
    0≤generalizedCauchyOnePointDensity s N hs x :=
  mul_nonneg (generalizedCauchyKernelPolynomial_eval_nonneg s N hs x) (cauchyWeight_pos _ _).le

theorem generalizedCauchyOnePointDensity_pos (s : ℝ) (N : ℕ) (hs : -1/2<s) (hN : 0<N) (x : ℝ) :
    0<generalizedCauchyOnePointDensity s N hs x :=
  mul_pos (generalizedCauchyKernelPolynomial_eval_pos s N hs hN x) (cauchyWeight_pos _ _)

theorem integrable_generalizedCauchyOnePointDensity (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    Integrable (generalizedCauchyOnePointDensity s N hs) := by
  by_cases hN : N=0
  · subst N
    have hzero : generalizedCauchyKernelPolynomial s 0 hs=0 := by
      exact Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    change Integrable (fun x : ℝ => (generalizedCauchyKernelPolynomial s 0 hs).eval x*
      cauchyWeight (s+((0:ℕ):ℝ)) x)
    simpa only [hzero, eval_zero, zero_mul] using (integrable_zero ℝ ℝ volume : Integrable (fun _ : ℝ => (0:ℝ)))
  apply integrable_cauchyPolynomial
  have hd : ((generalizedCauchyKernelPolynomial s N hs).natDegree:ℝ)≤
      (2:ℝ)*((N:ℝ)-1) := by
    have hc := natDegree_generalizedCauchyKernelPolynomial_le s N hs
    have hN1 : 1≤N := by omega
    have hcast : ((2*(N-1):ℕ):ℝ) = (2:ℝ)*((N:ℝ)-1) := by
      rw [Nat.cast_mul, Nat.cast_sub hN1]; norm_num
    rw [←hcast]
    exact_mod_cast hc
  linarith

theorem integral_generalizedCauchyOnePointDensity (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    (∫ x : ℝ, generalizedCauchyOnePointDensity s N hs x)=(N:ℝ) := by
  have hi (j : Fin N) : Integrable (fun x : ℝ =>
      (C ((generalizedCauchyFiniteNorm s N hs j)⁻¹)*
        (generalizedCauchyFinitePolynomial s N hs j)^2).eval x*cauchyWeight (s+(N:ℝ)) x) := by
    have h := integrable_pseudoJacobiSquare _ j.val
      (generalizedCauchyFinite_admissible s N hs j) (generalizedCauchyFinite_L2 s N hs j)
    simpa only [generalizedCauchyFinitePolynomial, eval_mul, eval_C, pow_two, mul_assoc] using
      h.const_mul ((generalizedCauchyFiniteNorm s N hs j)⁻¹)
  unfold generalizedCauchyOnePointDensity generalizedCauchyKernelPolynomial
  simp_rw [eval_finsetSum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  have hval (j : Fin N) : (∫ x : ℝ,
      (C ((generalizedCauchyFiniteNorm s N hs j)⁻¹)*
        (generalizedCauchyFinitePolynomial s N hs j)^2).eval x*cauchyWeight (s+(N:ℝ)) x)=1 := by
    change cauchyPolynomialIntegral _ _=1
    rw [cauchyPolynomialIntegral_C_mul]
    rw [pow_two]
    change (generalizedCauchyFiniteNorm s N hs j)⁻¹*generalizedCauchyFiniteNorm s N hs j=1
    exact inv_mul_cancel₀ (generalizedCauchyFiniteNorm_pos s N hs j).ne'
  simp_rw [hval]
  simp

end CauchyMoments
end
