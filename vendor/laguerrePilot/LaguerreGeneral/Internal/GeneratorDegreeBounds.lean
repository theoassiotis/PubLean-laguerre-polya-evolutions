module

public import LaguerreGeneral.Internal.InteractionDegree
public import LaguerreGeneral.Internal.SymmetricGenerators
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma exists_interaction_polynomial_degree (n m : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ p.totalDegree + m - 2 ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
      (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, (x i) ^ m / (x i - x j)) *
        partialExpr n i (fun y => MvPolynomial.eval y p) x) = MvPolynomial.eval x Q := by
  have hpair (i j : Fin n) : ∃ q : MvPolynomial (Fin n) ℝ,
      q.totalDegree ≤ p.totalDegree + m - 2 ∧
      ∀ x : Fin n → ℝ, x i ≠ x j →
        ((x i) ^ m * partialExpr n i (fun y => MvPolynomial.eval y p) x -
          (x j) ^ m * partialExpr n j (fun y => MvPolynomial.eval y p) x) / (x i - x j) =
            MvPolynomial.eval x q := by
    by_cases hij : i = j
    · subst j
      refine ⟨0, by simp only [MvPolynomial.totalDegree_zero, Nat.zero_le], ?_⟩
      intro x hx
      exact False.elim (hx rfl)
    · obtain ⟨q, _, hd, hq⟩ := exists_pair_interaction_polynomial_degree n m p hp i j hij
      exact ⟨q, hd, hq⟩
  choose q hdeg heval using hpair
  refine ⟨∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), q i j, ?_, ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact MvPolynomial.totalDegree_finsetSum_le (fun j _ => hdeg i j)
  · intro x hx
    rw [interaction_sum_eq_paired]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact heval i j x (hx.ne (Finset.mem_filter.mp hj).2.ne)

lemma exists_b2_polynomial_degree (n : ℕ) (θ : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) :
    ∃ B : MvPolynomial (Fin n) ℝ, B.totalDegree ≤ p.totalDegree - 1 ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        b2Expr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x B := by
  obtain ⟨Q, hdeg, hQ⟩ := exists_interaction_polynomial_degree n 1 p hp
  refine ⟨powerDiffusionPolynomial n 1 p + MvPolynomial.C (2 * θ) * Q, ?_, ?_⟩
  · have hD := totalDegree_powerDiffusionPolynomial_le n 1 p
    have hC := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 * θ)) Q
    rw [MvPolynomial.totalDegree_C, zero_add] at hC
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
  · intro x hx
    rw [b2Expr]
    simp only [map_add, map_mul, MvPolynomial.eval_C, eval_powerDiffusionPolynomial, pow_one]
    have hq := hQ x hx
    simp only [pow_one] at hq
    rw [hq]

lemma exists_jackDifferential_polynomial_degree (n : ℕ) (θ : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) :
    ∃ D : MvPolynomial (Fin n) ℝ, D.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        jackDifferentialExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x D := by
  obtain ⟨Q, hdeg, hQ⟩ := exists_interaction_polynomial_degree n 2 p hp
  refine ⟨powerDiffusionPolynomial n 2 p + MvPolynomial.C (2 * θ) * Q, ?_, ?_⟩
  · have hD := totalDegree_powerDiffusionPolynomial_le n 2 p
    have hC := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 * θ)) Q
    rw [MvPolynomial.totalDegree_C, zero_add] at hC
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
  · intro x hx
    rw [jackDifferentialExpr]
    simp only [map_add, map_mul, MvPolynomial.eval_C, eval_powerDiffusionPolynomial]
    rw [hQ x hx]

/-- Bounded-degree symmetric polynomial spaces are invariant under both source
generators; the Laguerre generator in fact lowers total degree by at least one. -/
lemma exists_symmetric_generator_polynomials_degree (n : ℕ) (d θ a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ L J : MvPolynomial (Fin n) ℝ,
      L.IsSymmetric ∧ J.IsSymmetric ∧ L.totalDegree ≤ p.totalDegree - 1 ∧
      J.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x L ∧
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x J := by
  obtain ⟨B, hBdeg, hB⟩ := exists_b2_polynomial_degree n θ p hp
  obtain ⟨D, hDdeg, hD⟩ := exists_jackDifferential_polynomial_degree n θ p hp
  let L := MvPolynomial.C 2 * B + MvPolynomial.C (θ * d) * b1Polynomial n p
  let J := MvPolynomial.C 2 * B - MvPolynomial.C 2 * D +
    MvPolynomial.C (2 * θ * a) * b1Polynomial n p -
      MvPolynomial.C (2 * θ * (a + b)) * eulerPolynomial n p
  have hC (c : ℝ) (q : MvPolynomial (Fin n) ℝ) :
      (MvPolynomial.C c * q).totalDegree ≤ q.totalDegree := by
    simpa only [MvPolynomial.totalDegree_C, zero_add] using MvPolynomial.totalDegree_mul (MvPolynomial.C c) q
  have hLdeg : L.totalDegree ≤ p.totalDegree - 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le ((hC _ _).trans hBdeg)
      ((hC _ _).trans (totalDegree_b1Polynomial_le n p)))
  have hJdeg : J.totalDegree ≤ p.totalDegree := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · apply (MvPolynomial.totalDegree_sub _ _).trans
        exact max_le ((hC _ _).trans (hBdeg.trans (Nat.sub_le _ _))) ((hC _ _).trans hDdeg)
      · exact (hC _ _).trans ((totalDegree_b1Polynomial_le n p).trans (Nat.sub_le _ _))
    · exact (hC _ _).trans (totalDegree_eulerPolynomial_le n p)
  have hrep (x : Fin n → ℝ) (hx : Function.Injective x) :
      laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x L ∧
      jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x J := by
    rw [LaguerreGeneral.laguerre_decomposition, LaguerreGeneral.jacobi_decomposition,
      hB x hx, hD x hx, b1Expr_polynomial_eval, b3Expr_polynomial_eval]
    simp only [L, J, map_add, map_sub, map_mul, MvPolynomial.eval_C, and_self]
  obtain ⟨Ls, Js, hLs, hJs, hs⟩ := exists_symmetric_generator_polynomials n d θ a b p hp
  have hL : L = Ls := polynomial_eq_of_eq_on_strictChamber n L Ls
    (fun x hx => (hrep x hx.injective).1.symm.trans (hs x hx.injective).1)
  have hJ : J = Js := polynomial_eq_of_eq_on_strictChamber n J Js
    (fun x hx => (hrep x hx.injective).2.symm.trans (hs x hx.injective).2)
  exact ⟨L, J, hL.symm ▸ hLs, hJ.symm ▸ hJs, hLdeg, hJdeg, hrep⟩

end LaguerreGeneral.Internal
