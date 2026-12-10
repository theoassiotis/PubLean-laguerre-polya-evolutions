module

public import LaguerreGeneral.Internal.ChamberCalculus
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial Set

namespace LaguerreGeneral.Internal

/-- Equality on the signed strict chamber determines a real polynomial uniquely. -/
lemma polynomial_eq_of_eq_on_strictChamber (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ)
    (h : ∀ x : Fin n → ℝ, StrictMono x → MvPolynomial.eval x P = MvPolynomial.eval x Q) : P = Q := by
  apply MvPolynomial.funext_set (fun i : Fin n => Set.Ioo (i.val : ℝ) (i.val + 1))
    (fun i => Set.Ioo_infinite (by linarith))
  intro x hx
  apply h x
  intro i j hij
  have hgap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
  exact ((hx i (Set.mem_univ i)).2.trans_le hgap).trans (hx j (Set.mem_univ j)).1

lemma eval_pderiv_comp_perm (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    MvPolynomial.eval (x ∘ e) (MvPolynomial.pderiv i p) =
      MvPolynomial.eval x (MvPolynomial.pderiv (e i) p) := by
  rw [← MvPolynomial.eval_rename]
  rw [← MvPolynomial.pderiv_rename e.injective i p, hp e]

lemma eval_second_pderiv_comp_perm (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    MvPolynomial.eval (x ∘ e) (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) =
      MvPolynomial.eval x (MvPolynomial.pderiv (e i) (MvPolynomial.pderiv (e i) p)) := by
  rw [← MvPolynomial.eval_rename,
    ← MvPolynomial.pderiv_rename e.injective i (MvPolynomial.pderiv i p),
    ← MvPolynomial.pderiv_rename e.injective i p, hp e]

lemma sum_erase_comp_perm (n : ℕ) (e : Equiv.Perm (Fin n)) (i : Fin n) (F : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.erase i, F (e j)) = ∑ j ∈ Finset.univ.erase (e i), F j := by
  apply Finset.sum_bij (fun j _ => e j)
  · intro j hj
    exact Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  · intro j _ k _ hjk
    exact e.injective hjk
  · intro j hj
    refine ⟨e.symm j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply j⟩
    intro heq
    exact (Finset.mem_erase.mp hj).1 (by simpa only [Equiv.apply_symm_apply] using congrArg e heq)
  · intro j _
    rfl

lemma laguerreGenerator_polynomial_comp_perm (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) (x ∘ e) =
      laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x := by
  unfold laguerreGeneratorExpr
  simp_rw [partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    eval_pderiv_comp_perm n p hp x e, eval_second_pderiv_comp_perm n p hp x e]
  simp only [Function.comp_apply]
  have hrow (i : Fin n) : (∑ j ∈ Finset.univ.erase i, 2 * x (e i) / (x (e i) - x (e j))) =
      ∑ j ∈ Finset.univ.erase (e i), 2 * x (e i) / (x (e i) - x j) :=
    sum_erase_comp_perm n e i (fun j => 2 * x (e i) / (x (e i) - x j))
  simp_rw [hrow]
  apply congrArg₂ (· + ·)
  · exact Equiv.sum_comp e (fun i => 2 * x i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)))
  · congr 1
    exact Equiv.sum_comp e (fun i => (d / 2 + ∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j)) *
      MvPolynomial.eval x (MvPolynomial.pderiv i p))

lemma jacobiGenerator_polynomial_comp_perm (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) (x ∘ e) =
      jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x := by
  unfold jacobiGeneratorExpr
  simp_rw [partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    eval_pderiv_comp_perm n p hp x e, eval_second_pderiv_comp_perm n p hp x e]
  simp only [Function.comp_apply]
  have hrow (i : Fin n) : (∑ j ∈ Finset.univ.erase i,
      2 * x (e i) * (1 - x (e i)) / (x (e i) - x (e j))) =
      ∑ j ∈ Finset.univ.erase (e i), 2 * x (e i) * (1 - x (e i)) / (x (e i) - x j) :=
    sum_erase_comp_perm n e i (fun j => 2 * x (e i) * (1 - x (e i)) / (x (e i) - x j))
  simp_rw [hrow]
  apply congrArg₂ (· + ·)
  · exact Equiv.sum_comp e (fun i => 2 * x i * (1 - x i) *
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)))
  · congr 1
    exact Equiv.sum_comp e (fun i => (a - (a + b) * x i +
      ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)) *
      MvPolynomial.eval x (MvPolynomial.pderiv i p))

/-- The off-collision polynomial representatives of both generators can be
chosen symmetric. Equality on one strict chamber proves polynomial symmetry. -/
lemma exists_symmetric_generator_polynomials (n : ℕ) (d θ a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ L J : MvPolynomial (Fin n) ℝ, L.IsSymmetric ∧ J.IsSymmetric ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x L ∧
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x J := by
  obtain ⟨L, J, hrep⟩ := exists_generator_polynomials n d θ a b p hp
  refine ⟨L, J, ?_, ?_, hrep⟩
  · intro e
    apply polynomial_eq_of_eq_on_strictChamber n
    intro x hx
    rw [MvPolynomial.eval_rename,
      ← (hrep (x ∘ e) (hx.injective.comp e.injective)).1,
      laguerreGenerator_polynomial_comp_perm n d θ p hp x e, (hrep x hx.injective).1]
  · intro e
    apply polynomial_eq_of_eq_on_strictChamber n
    intro x hx
    rw [MvPolynomial.eval_rename,
      ← (hrep (x ∘ e) (hx.injective.comp e.injective)).2,
      jacobiGenerator_polynomial_comp_perm n a b θ p hp x e, (hrep x hx.injective).2]

end LaguerreGeneral.Internal
