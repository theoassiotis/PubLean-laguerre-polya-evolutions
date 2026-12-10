module

public import OV.OrbitalResidues

/-! # Open interlacing gaps and the signs of the inverse residues -/

@[expose] public section

open Finset Polynomial Set

namespace OV.Orbital

/-- All interlacing inequalities are strict; N=0 is included. -/
def StrictInterlaces {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) : Prop :=
  ∀ i, x.x i < y.x i.castSucc ∧ y.x i.succ < x.x i

theorem StrictInterlaces.interlaces {N : ℕ} {x : Tuple N} {y : Tuple (N + 1)}
    (h : StrictInterlaces x y) : Interlaces x y := fun i => ⟨(h i).1.le, (h i).2.le⟩

theorem StrictInterlaces.strictAnti {N : ℕ} {x : Tuple N} {y : Tuple (N + 1)}
    (h : StrictInterlaces x y) : StrictAnti x.x := by
  intro i j hij
  have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
  exact ((h j).1.trans_le (y.ordered hm)).trans (h i).2

theorem strictInterlaces_interlacingRoots {N : ℕ} (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (d : Weights N) (hd : ∀ j, 0 < d.val j) :
    StrictInterlaces (interlacingRoots y d) y := by
  have hroot (i : Fin N) :
      (weightedDeletePolynomial y d.val).eval ((interlacingRoots y d).x i) = 0 := by
    rw [(interlacingRoots_spec y d).2, rootPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hend (j : Fin (N + 1)) :
      (weightedDeletePolynomial y d.val).eval (y.x j) ≠ 0 := by
    have h := weighted_eval_sign y hy d.val hd j
    intro he
    rw [he, mul_zero] at h
    exact (lt_irrefl 0) h
  intro i
  have hi := (interlacingRoots_spec y d).1 i
  constructor
  · apply lt_of_le_of_ne hi.1
    intro he
    exact hend i.castSucc (he ▸ hroot i)
  · apply lt_of_le_of_ne hi.2
    intro he
    exact hend i.succ (he.symm ▸ hroot i)

private theorem card_lower_indices {N : ℕ} (j : Fin (N + 1)) :
    #(univ.filter (fun i : Fin N => i.val < j.val)) = j.val := by
  classical
  calc
    _ = #(univ : Finset (Fin j.val)) := by
      apply Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
      · intro i hi; exact mem_univ _
      · intro i hi k hk he; exact Fin.ext (congrArg (fun t : Fin j.val => t.val) he)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨mem_univ _, k.isLt⟩
    _ = _ := by simp

/-- Sign-corrected evaluation of the monic root polynomial. -/
theorem signed_root_eval {N : ℕ} (y : Tuple (N + 1)) (x : Tuple N) (j : Fin (N + 1)) :
    (-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j) =
      ∏ i, if i.val < j.val then x.x i - y.x j else y.x j - x.x i := by
  classical
  have hs : (∏ i : Fin N, if i.val < j.val then (-1 : ℝ) else 1) = (-1 : ℝ) ^ j.val := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one, card_lower_indices]
  rw [← hs, rootPolynomial, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs <;> ring

theorem signed_root_eval_nonneg {N : ℕ} {y : Tuple (N + 1)} {x : Tuple N}
    (h : Interlaces x y) (j : Fin (N + 1)) :
    0 ≤ (-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j) := by
  rw [signed_root_eval]
  apply Finset.prod_nonneg
  intro i _
  split_ifs with hij
  · have hm : i.succ ≤ j := by change i.val + 1 ≤ j.val; omega
    exact sub_nonneg.mpr ((y.ordered hm).trans (h i).2)
  · have hm : j ≤ i.castSucc := by change j.val ≤ i.val; omega
    exact sub_nonneg.mpr (((h i).1).trans (y.ordered hm))

theorem signed_root_eval_pos {N : ℕ} {y : Tuple (N + 1)} {x : Tuple N}
    (h : StrictInterlaces x y) (j : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j) := by
  rw [signed_root_eval]
  apply Finset.prod_pos
  intro i _
  split_ifs with hij
  · have hm : i.succ ≤ j := by change i.val + 1 ≤ j.val; omega
    exact sub_pos.mpr ((y.ordered hm).trans_lt (h i).2)
  · have hm : j ≤ i.castSucc := by change j.val ≤ i.val; omega
    exact sub_pos.mpr (((h i).1).trans_le (y.ordered hm))

/-- The inverse residues are normalized nonnegative weights on the entire
closed interlacing region, including boundary roots. -/
theorem residueWeights_nonneg {N : ℕ} {y : Tuple (N + 1)} (hy : StrictAnti y.x)
    {x : Tuple N} (h : Interlaces x y) (j : Fin (N + 1)) : 0 ≤ residueWeights y x j := by
  have he : residueWeights y x j =
      ((-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j)) /
        ((-1 : ℝ) ^ j.val * ∏ k ∈ univ.erase j, (y.x j - y.x k)) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rfl
  rw [he]
  exact div_nonneg (signed_root_eval_nonneg h j) (delete_product_sign y hy j).le

theorem residueWeights_pos {N : ℕ} {y : Tuple (N + 1)} (hy : StrictAnti y.x)
    {x : Tuple N} (h : StrictInterlaces x y) (j : Fin (N + 1)) : 0 < residueWeights y x j := by
  have hn := signed_root_eval_pos h j
  have hd := delete_product_sign y hy j
  have he : residueWeights y x j =
      ((-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j)) /
        ((-1 : ℝ) ^ j.val * ∏ k ∈ univ.erase j, (y.x j - y.x k)) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rfl
  rw [he]
  exact div_pos hn hd

end OV.Orbital
