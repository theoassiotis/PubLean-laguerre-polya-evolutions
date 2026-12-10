module

public import OV.GammaRootDerivative

/-! # The augmented root substitution maps onto the positive Gamma orthant -/

@[expose] public section

open Finset Set

namespace OV.Orbital

def GammaRootDomain {N : ℕ} (y : Tuple (N + 1)) : Set (Fin (N + 1) → ℝ) :=
  {r | 0 < r (Fin.last N) ∧ ∀ i : Fin N, r i.castSucc < y.x i.castSucc ∧ y.x i.succ < r i.castSucc}

def gammaRootTuple {N : ℕ} (y : Tuple (N + 1)) (r : Fin (N + 1) → ℝ)
    (hr : r ∈ GammaRootDomain y) : Tuple N where
  x i := r i.castSucc
  ordered := by
    intro i j hij
    rcases eq_or_lt_of_le hij with he | hlt
    · subst j; exact le_rfl
    · have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
      exact (((hr.2 j).1.trans_le (y.ordered hm)).trans (hr.2 i).2).le

theorem gammaRootTuple_strictInterlaces {N : ℕ} (y : Tuple (N + 1))
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    StrictInterlaces (gammaRootTuple y r hr) y := hr.2

theorem isOpen_gammaRootDomain {N : ℕ} (y : Tuple (N + 1)) : IsOpen (GammaRootDomain y) := by
  unfold GammaRootDomain
  simp only [ofPred_and, ofPred_forall]
  apply (isOpen_lt continuous_const (continuous_apply (Fin.last N))).inter
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (continuous_apply i.castSucc) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply i.castSucc)))

theorem gammaRootMap_eq_residues {N : ℕ} (y : Tuple (N + 1))
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) (j : Fin (N + 1)) :
    gammaRootMap y.x r j = r (Fin.last N) * residueWeights y (gammaRootTuple y r hr) j := by
  simp only [gammaRootMap, residueWeights, rootPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, gammaRootTuple, topDeleteProduct]
  ring

theorem gammaRootMap_sum {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    ∑ j, gammaRootMap y.x r j = r (Fin.last N) := by
  simp_rw [gammaRootMap_eq_residues y r hr]
  rw [← Finset.mul_sum, residueWeights_sum y hy.injective, mul_one]

theorem gammaRootMap_positive {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    ∀ j, 0 < gammaRootMap y.x r j := by
  intro j
  rw [gammaRootMap_eq_residues y r hr]
  exact mul_pos hr.1 (residueWeights_pos hy (gammaRootTuple_strictInterlaces y r hr) j)

noncomputable def gammaRootInverse {N : ℕ} (y : Tuple (N + 1))
    (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (interlacingRoots y (normalizeGammaVector u)).x (∑ j, u j)

theorem gammaRootInverse_mem {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (u : Fin (N + 1) → ℝ) (hu : ∀ j, 0 < u j) : gammaRootInverse y u ∈ GammaRootDomain y := by
  have ht : 0 < ∑ j, u j := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  have hd : ∀ j, 0 < (normalizeGammaVector u).val j := by
    rw [normalizeGammaVector_of_pos hu]
    exact fun j => div_pos (hu j) ht
  refine ⟨?_, ?_⟩
  · simpa only [gammaRootInverse, Fin.snoc_last] using ht
  · intro i
    simpa only [gammaRootInverse, Fin.snoc_castSucc] using
      (strictInterlaces_interlacingRoots y hy (normalizeGammaVector u) hd i)

theorem gammaRootMap_inverse {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (u : Fin (N + 1) → ℝ) (hu : ∀ j, 0 < u j) :
    gammaRootMap y.x (gammaRootInverse y u) = u := by
  have ht : (∑ j, u j) ≠ 0 := (Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty).ne'
  funext j
  have he := gammaRootMap_eq_residues y (gammaRootInverse y u) (gammaRootInverse_mem y hy u hu) j
  have hx : gammaRootTuple y (gammaRootInverse y u) (gammaRootInverse_mem y hy u hu) =
      interlacingRoots y (normalizeGammaVector u) := by
    apply Tuple.ext
    funext i
    simp [gammaRootTuple, gammaRootInverse]
  rw [he, hx, residueWeights_interlacingRoots y hy.injective,
    normalizeGammaVector_of_pos hu]
  simp only [gammaRootInverse, Fin.snoc_last]
  exact mul_div_cancel₀ (u j) ht

theorem gammaRootInverse_map {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    gammaRootInverse y (gammaRootMap y.x r) = r := by
  have hp := gammaRootMap_positive y hy r hr
  have hd : normalizeGammaVector (gammaRootMap y.x r) =
      weightsOfInterlaces y hy (gammaRootTuple y r hr) (gammaRootTuple_strictInterlaces y r hr).interlaces := by
    apply Subtype.ext
    rw [normalizeGammaVector_of_pos hp]
    funext j
    rw [gammaRootMap_sum y hy r hr, gammaRootMap_eq_residues y r hr]
    exact mul_div_cancel_left₀ _ hr.1.ne'
  unfold gammaRootInverse
  rw [hd, interlacingRoots_weightsOfInterlaces, gammaRootMap_sum y hy r hr]
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [gammaRootTuple]

theorem gammaRootMap_injOn {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    InjOn (gammaRootMap y.x) (GammaRootDomain y) := by
  intro r hr s hs he
  calc
    r = gammaRootInverse y (gammaRootMap y.x r) := (gammaRootInverse_map y hy r hr).symm
    _ = gammaRootInverse y (gammaRootMap y.x s) := congrArg (gammaRootInverse y) he
    _ = s := gammaRootInverse_map y hy s hs

theorem gammaRootMap_image {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    gammaRootMap y.x '' GammaRootDomain y = {u | ∀ j, 0 < u j} := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact gammaRootMap_positive y hy r hr
  · intro hu
    exact ⟨gammaRootInverse y u, gammaRootInverse_mem y hy u hu, gammaRootMap_inverse y hy u hu⟩

end OV.Orbital
