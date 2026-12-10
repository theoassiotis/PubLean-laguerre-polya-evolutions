module

public import InterlacingDiffusions.Kernel.FlowBlockPositivity
public import Mathlib.Data.Fintype.Card

/-! Exact ordered source ranks for the two interlacing conventions. -/

@[expose] public section
noncomputable section
open Function

namespace InterlacingDiffusions

/-- Reindex a finite natural rank vector that exhausts its rank space. -/
def rankEquivOfNatural {K : Type*} [Fintype K] {m : ℕ}
    (rank : K → ℕ) (hBound : ∀ k, rank k < m) (hInj : Injective rank)
    (hCard : Fintype.card K = m) : Fin m ≃ K := by
  let f (k : K) : Fin m := ⟨rank k,hBound k⟩
  have hi : Injective f := fun _ _ h => hInj (congrArg Fin.val h)
  have hC : Fintype.card K = Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hCard
  have hs := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hC)).mp hi
  exact (Equiv.ofBijective f ⟨hi,hs⟩).symm

/-- Unequal order, starting and ending with an X rank. -/
def unequalFlowRankEquiv (n : ℕ) : Fin (2 * n + 1) ≃ Fin (n+1) ⊕ Fin n := by
  apply rankEquivOfNatural unequalFlowRank
  · intro i
    cases i with
    | inl i => simp only [unequalFlowRank]; have := i.isLt; omega
    | inr i => simp only [unequalFlowRank]; have := i.isLt; omega
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;> simp only [unequalFlowRank] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega

/-- Equal order, starting with Y and ending with X. -/
def equalFlowRankEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n := by
  apply rankEquivOfNatural equalFlowRank
  · intro i
    cases i with
    | inl i => simp only [equalFlowRank]; have := i.isLt; omega
    | inr i => simp only [equalFlowRank]; have := i.isLt; omega
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;> simp only [equalFlowRank] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · simp only [Fintype.card_sum,Fintype.card_fin]
    omega

@[simp] theorem unequalFlowRankEquiv_symm_val {n : ℕ} (k : Fin (n+1) ⊕ Fin n) :
    ((unequalFlowRankEquiv n).symm k).val = unequalFlowRank k := rfl

@[simp] theorem equalFlowRankEquiv_symm_val {n : ℕ} (k : Fin n ⊕ Fin n) :
    ((equalFlowRankEquiv n).symm k).val = equalFlowRank k := rfl

private theorem strictMono_of_consecutive_ranks {K : Type*} {m : ℕ}
    (r : Fin m ≃ K) (f : K → ℝ)
    (h : ∀ i j, (r.symm i).val + 1 = (r.symm j).val → f i < f j) :
    StrictMono (f ∘ r) := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply h
    simp only [Equiv.symm_apply_apply,Fin.val_castSucc,Fin.val_succ]

/-- The strictly interlacing unequal coordinates are strictly ordered in
the literal unequal source rank enumeration. -/
theorem strictMono_unequalFlowRankEquiv {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (h : ∀ i, x i.castSucc < y i ∧ y i < x i.succ) :
    StrictMono (Sum.elim x y ∘ unequalFlowRankEquiv n) := by
  apply strictMono_of_consecutive_ranks
  intro p q hp
  rcases p with i|i <;> rcases q with j|j <;>
    simp only [unequalFlowRankEquiv_symm_val,unequalFlowRank] at hp
  · omega
  · have he : i = j.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    simpa only [he,Sum.elim_inl,Sum.elim_inr] using (h j).1
  · have he : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    simpa only [he,Sum.elim_inl,Sum.elim_inr] using (h i).2
  · omega

/-- The strictly interlacing equal coordinates are strictly ordered in
the literal equal source rank enumeration. -/
theorem strictMono_equalFlowRankEquiv {n : ℕ} (x y : Fin n → ℝ)
    (h₀ : ∀ i, y i < x i) (h₁ : ∀ i j, i.val + 1 = j.val → x i < y j) :
    StrictMono (Sum.elim x y ∘ equalFlowRankEquiv n) := by
  apply strictMono_of_consecutive_ranks
  intro p q hp
  rcases p with i|i <;> rcases q with j|j <;>
    simp only [equalFlowRankEquiv_symm_val,equalFlowRank] at hp
  · omega
  · exact h₁ i j (by omega)
  · have he : i = j := Fin.ext (by omega)
    simpa only [he,Sum.elim_inl,Sum.elim_inr] using h₀ j
  · omega

end InterlacingDiffusions
