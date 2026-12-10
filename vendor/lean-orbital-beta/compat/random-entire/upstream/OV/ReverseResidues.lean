module

public import OV.BorderedRoots

/-! # Inverse residues and trace for Neretin's reverse substitution -/

@[expose] public section

open Polynomial Finset Matrix

namespace OV.Orbital

noncomputable def reverseResidues {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) (i : Fin N) : ℝ :=
  -(rootPolynomial y).eval (x.x i) / ∏ k ∈ univ.erase i, (x.x i - x.x k)

noncomputable def traceIncrement {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) : ℝ :=
  (∑ j, y.x j) - ∑ i, x.x i

theorem coordinate_delete_product_ne_zero {N : ℕ} (x : Tuple N) (hx : Function.Injective x.x) (i : Fin N) :
    (∏ k ∈ univ.erase i, (x.x i - x.x k)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hx he).symm)

theorem rootPolynomial_coeff_trace {N : ℕ} (y : Tuple (N + 1)) :
    (rootPolynomial y).coeff N = -∑ j, y.x j := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred univ y.x (by simp)
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, rootPolynomial] using h

/-- N distinct evaluations and the two highest coefficients determine a
monic polynomial of degree N+1, including the empty-node case N=0. -/
theorem eq_of_monic_trace_and_evals {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x)
    (p q : ℝ[X]) (hp : p.IsMonicOfDegree (N + 1)) (hq : q.IsMonicOfDegree (N + 1))
    (hc : p.coeff N = q.coeff N) (he : ∀ i, p.eval (x i) = q.eval (x i)) : p = q := by
  by_contra hn
  have hr : p - q ≠ 0 := sub_ne_zero.mpr hn
  have hd := hp.natDegree_sub_lt (by omega) hq
  have hz : (p - q).coeff N = 0 := by rw [Polynomial.coeff_sub, hc, sub_self]
  have hne : (p - q).natDegree ≠ N := by
    intro h
    apply (Polynomial.leadingCoeff_ne_zero.mpr hr)
    rw [← Polynomial.coeff_natDegree, h, hz]
  have hdeg : (p - q).natDegree < N := by omega
  apply hr
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i; simp only [Polynomial.eval_sub, he i, sub_self]
  · simpa only [Fintype.card_fin] using hdeg

/-- The reverse residues reproduce the original top polynomial, without
requiring interlacing for this algebraic identity. -/
theorem borderedPolynomial_reverseResidues {N : ℕ} (x : Tuple N) (hx : Function.Injective x.x)
    (y : Tuple (N + 1)) :
    borderedPolynomial x (reverseResidues x y) (traceIncrement x y) = rootPolynomial y := by
  apply eq_of_monic_trace_and_evals x.x hx _ _
    (borderedPolynomial_isMonicOfDegree _ _ _) ⟨rootPolynomial_natDegree y, rootPolynomial_monic y⟩
  · rw [borderedPolynomial_coeff_trace, rootPolynomial_coeff_trace, traceIncrement]
    ring
  · intro i
    rw [borderedPolynomial_eval_entry, reverseResidues]
    have hd := coordinate_delete_product_ne_zero x hx i
    field_simp

/-- Sign of the top polynomial at a strictly interlacing lower coordinate. -/
theorem signed_top_eval_pos {N : ℕ} (x : Tuple N) (y : Tuple (N + 1))
    (h : StrictInterlaces x y) (i : Fin N) :
    0 < (-1 : ℝ) ^ (i.val + 1) * (rootPolynomial y).eval (x.x i) := by
  let z : Tuple (N + 2) := ⟨fun _ => x.x i, fun _ _ _ => le_rfl⟩
  have he := signed_root_eval z y i.succ.castSucc
  change (-1 : ℝ) ^ (i.val + 1) * (rootPolynomial y).eval (x.x i) = _ at he
  rw [he]
  apply Finset.prod_pos
  intro j _
  split_ifs with hji
  · have hm : j ≤ i.castSucc := by change j.val ≤ i.val; change j.val < i.val + 1 at hji; omega
    exact sub_pos.mpr ((h i).1.trans_le (y.ordered hm))
  · have hm : i.succ ≤ j := by change i.val + 1 ≤ j.val; change ¬j.val < i.val + 1 at hji; omega
    exact sub_pos.mpr ((y.ordered hm).trans_lt (h i).2)

theorem reverseResidues_pos {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) (y : Tuple (N + 1))
    (h : StrictInterlaces x y) (i : Fin N) : 0 < reverseResidues x y i := by
  have hn := signed_top_eval_pos x y h i
  have hd := coordinate_delete_product_sign x hx i
  have he : reverseResidues x y i =
      ((-1 : ℝ) ^ i.val * -(rootPolynomial y).eval (x.x i)) /
        ((-1 : ℝ) ^ i.val * ∏ k ∈ univ.erase i, (x.x i - x.x k)) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rfl
  rw [he]
  apply div_pos _ hd
  rw [pow_succ] at hn
  nlinarith

theorem reverseResidues_borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    reverseResidues x (borderedRoots x hx ξ hξ η) = ξ := by
  funext i
  unfold reverseResidues
  rw [← (borderedRoots_spec x hx ξ hξ η).2, borderedPolynomial_eval_entry]
  have hd := coordinate_delete_product_ne_zero x hx.injective i
  field_simp

theorem traceIncrement_borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    traceIncrement x (borderedRoots x hx ξ hξ η) = η := by
  have he := congrArg (fun p : ℝ[X] => p.coeff N) (borderedRoots_spec x hx ξ hξ η).2
  rw [borderedPolynomial_coeff_trace, rootPolynomial_coeff_trace] at he
  unfold traceIncrement
  linarith

theorem borderedRoots_reverseResidues {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Tuple (N + 1)) (h : StrictInterlaces x y) :
    borderedRoots x hx (reverseResidues x y) (reverseResidues_pos x hx y h) (traceIncrement x y) = y := by
  apply rootPolynomial_injective (N + 1)
  exact (borderedRoots_spec x hx _ _ _).2.symm.trans (borderedPolynomial_reverseResidues x hx.injective y)

end OV.Orbital
