module

public import OV.BorderedPolynomial

/-! # Recovering roots from alternating values at a larger test row -/

@[expose] public section

open Polynomial Finset

namespace OV.Orbital

/-- Lagrange interpolation applies to any monic polynomial of the right
degree, before its real-rootedness has been established. -/
theorem weightedDeletePolynomial_interpolate {N : ℕ} (z : Tuple (N + 1))
    (hz : Function.Injective z.x) (p : ℝ[X]) (hp : p.natDegree ≤ N) :
    weightedDeletePolynomial z (fun j => p.eval (z.x j) /
      ∏ k ∈ univ.erase j, (z.x j - z.x k)) = p := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hz
  · intro j
    rw [weightedDeletePolynomial_eval_entry, div_mul_cancel₀ _ (delete_product_ne_zero z hz j)]
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (max_le (weightedDeletePolynomial_natDegree_le z _) hp) (Nat.lt_succ_self N)

/-- Alternating nonzero endpoint values give the strict root representation
using the already constructed weighted-root map. -/
theorem exists_roots_of_alternating {N : ℕ} (z : Tuple (N + 2)) (hz : StrictAnti z.x)
    (p : ℝ[X]) (hp : p.IsMonicOfDegree (N + 1))
    (hsign : ∀ j, 0 < (-1 : ℝ) ^ j.val * p.eval (z.x j)) :
    ∃ y : Tuple (N + 1), StrictInterlaces y z ∧ p = rootPolynomial y := by
  let d (j : Fin (N + 2)) := p.eval (z.x j) / ∏ k ∈ univ.erase j, (z.x j - z.x k)
  have hd (j) : 0 < d j := by
    have he : d j = ((-1 : ℝ) ^ j.val * p.eval (z.x j)) /
        ((-1 : ℝ) ^ j.val * ∏ k ∈ univ.erase j, (z.x j - z.x k)) := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rw [he]
    exact div_pos (hsign j) (delete_product_sign z hz j)
  have he : weightedDeletePolynomial z d = p := weightedDeletePolynomial_interpolate z hz.injective p hp.natDegree_eq.le
  have hsum : ∑ j, d j = 1 := by
    have hh := congrArg (fun q : ℝ[X] => q.coeff (N + 1)) he
    rw [weightedDeletePolynomial_coeff] at hh
    exact hh.trans (by simpa only [hp.natDegree_eq] using hp.monic.coeff_natDegree)
  let w : Weights (N + 1) := ⟨d, (fun j => (hd j).le), hsum⟩
  refine ⟨interlacingRoots z w, strictInterlaces_interlacingRoots z hz w hd, ?_⟩
  exact he.symm.trans (interlacingRoots_spec z w).2

theorem strictAnti_snoc {N : ℕ} (f : Fin N → ℝ) (hf : StrictAnti f) (L : ℝ)
    (hL : ∀ i, L < f i) : StrictAnti (Fin.snoc f L) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i => simpa using hL i
  | cast j =>
    induction i using Fin.lastCases with
    | last => have := j.isLt; simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij; omega
    | cast i => simpa using hf (show i < j by exact hij)

theorem strictAnti_cons {N : ℕ} (f : Fin N → ℝ) (hf : StrictAnti f) (R : ℝ)
    (hR : ∀ i, f i < R) : StrictAnti (Fin.cons R f) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simpa using hR j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j => simpa using hf (Fin.succ_lt_succ_iff.mp hij)

end OV.Orbital
