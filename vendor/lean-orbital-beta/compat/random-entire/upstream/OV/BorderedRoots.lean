module

public import OV.AlternatingPolynomialRoots

/-! # Strict reverse interlacing roots for positive Neretin residues -/

@[expose] public section

open Polynomial Finset Set

namespace OV.Orbital

theorem coordinate_delete_product_sign {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) (i : Fin N) :
    0 < (-1 : ℝ) ^ i.val * ∏ k ∈ univ.erase i, (x.x i - x.x k) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N => exact delete_product_sign x hx i

/-- The reverse map has one larger root tuple, strictly interlacing the fixed
lower row, for every positive residue vector and every real trace increment. -/
theorem exists_bordered_roots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    ∃ y : Tuple (N + 1), StrictInterlaces x y ∧ borderedPolynomial x ξ η = rootPolynomial y := by
  let p := borderedPolynomial x ξ η
  have hp := borderedPolynomial_isMonicOfDegree x ξ η
  obtain ⟨a, ha⟩ := Polynomial.exists_min_root p hp.monic.ne_zero
  obtain ⟨b, hb⟩ := Polynomial.exists_max_root p hp.monic.ne_zero
  let S := ∑ i, |x.x i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hi (i : Fin N) : |x.x i| ≤ S :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x.x j)) (mem_univ i)
  let A := |a| + |b| + S + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have haA : -A < a := by dsimp [A]; linarith [neg_abs_le a, abs_nonneg b]
  have hbA : b < A := by dsimp [A]; linarith [le_abs_self b, abs_nonneg a]
  have hxA (i : Fin N) : -A < x.x i ∧ x.x i < A := by
    dsimp [A]
    constructor <;> linarith [hi i, neg_abs_le (x.x i), le_abs_self (x.x i), abs_nonneg a, abs_nonneg b]
  have hpA : 0 < p.eval A := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun z hz => (hb z hz).trans_lt hbA) (by rw [hp.leadingCoeff_eq]; norm_num)
  have hpL : 0 < (-1 : ℝ) ^ (N + 1) * p.eval (-A) := by
    have he := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (fun z hz => haA.trans_le (ha z hz)) (show 0 ≤ p.leadingCoeff by rw [hp.leadingCoeff_eq]; norm_num)
    have hdeg : p.natDegree = N + 1 := hp.natDegree_eq
    simpa only [hdeg, Int.cast_negOnePow_natCast] using he
  let f : Fin (N + 2) → ℝ := Fin.cons A (Fin.snoc x.x (-A))
  have hf : StrictAnti f := by
    apply strictAnti_cons _ (strictAnti_snoc x.x hx (-A) (fun i => (hxA i).1))
    intro i
    induction i using Fin.lastCases with
    | last => simpa using (show -A < A by linarith)
    | cast i => simpa using (hxA i).2
  let z : Tuple (N + 2) := ⟨f, hf.antitone⟩
  have hsign (j : Fin (N + 2)) : 0 < (-1 : ℝ) ^ j.val * p.eval (z.x j) := by
    induction j using Fin.cases with
    | zero => simpa [z, f] using hpA
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa [z, f] using hpL
      | cast j =>
        have hpos := mul_pos (hξ j) (coordinate_delete_product_sign x hx j)
        simp only [z, f, Fin.cons_succ, Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
        change 0 < (-1 : ℝ) ^ (j.val + 1) * (borderedPolynomial x ξ η).eval (x.x j)
        rw [borderedPolynomial_eval_entry, pow_succ]
        nlinarith [hpos]
  obtain ⟨y, hy, he⟩ := exists_roots_of_alternating z hf p hp hsign
  refine ⟨y, ?_, he⟩
  intro i
  constructor
  · simpa only [z, f, Fin.cons_succ, Fin.snoc_castSucc] using (hy i.castSucc).2
  · have hi := (hy i.succ).1
    have heidx : i.succ.castSucc = i.castSucc.succ := by apply Fin.ext; rfl
    rw [heidx] at hi
    simpa only [z, f, Fin.cons_succ, Fin.snoc_castSucc] using hi

noncomputable def borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) : Tuple (N + 1) :=
  Classical.choose (exists_bordered_roots x hx ξ hξ η)

theorem borderedRoots_spec {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    StrictInterlaces x (borderedRoots x hx ξ hξ η) ∧
      borderedPolynomial x ξ η = rootPolynomial (borderedRoots x hx ξ hξ η) :=
  Classical.choose_spec (exists_bordered_roots x hx ξ hξ η)

end OV.Orbital
