module

public import OV.StrictOrbitalRoots

@[expose] public section

open Filter Finset Polynomial Set
open scoped Topology

namespace OV.Orbital

/-- Evaluation of the link polynomial depends continuously on the top row and weights. -/
theorem continuous_weighted_eval (N : ℕ) (t : ℝ) :
    Continuous (fun p : Tuple (N + 1) × (Fin (N + 1) → ℝ) =>
      (weightedDeletePolynomial p.1 p.2).eval t) := by
  simp only [weightedDeletePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, deletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply continuous_finsetSum
  intro j _
  apply ((continuous_apply j).comp continuous_snd).mul
  apply continuous_finsetProd
  intro k _
  exact continuous_const.sub ((Tuple.continuous_entry k).comp continuous_fst)

theorem continuous_root_eval (N : ℕ) (t : ℝ) :
    Continuous (fun x : Tuple N => (rootPolynomial x).eval t) := by
  simp only [rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact continuous_finsetProd _ (fun i _ => continuous_const.sub (Tuple.continuous_entry i))

/-- A limit of interlacing real-root representations is a representation with all
multiplicities retained, even when several adjacent gaps collapse. -/
theorem limit_root_representation {N : ℕ} {y : Tuple (N + 1)} {d : Fin (N + 1) → ℝ}
    {yn : ℕ → Tuple (N + 1)} {dn : ℕ → Fin (N + 1) → ℝ} {xn : ℕ → Tuple N} {x : Tuple N}
    (hy : Tendsto yn atTop (𝓝 y)) (hd : Tendsto dn atTop (𝓝 d))
    (hx : Tendsto xn atTop (𝓝 x))
    (hr : ∀ n, Interlaces (xn n) (yn n) ∧ weightedDeletePolynomial (yn n) (dn n) = rootPolynomial (xn n)) :
    Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  refine ⟨?_, ?_⟩
  · intro i
    have hx' := (Tuple.continuous_entry i).continuousAt.tendsto.comp hx
    have hyu := (Tuple.continuous_entry i.castSucc).continuousAt.tendsto.comp hy
    have hyl := (Tuple.continuous_entry i.succ).continuousAt.tendsto.comp hy
    exact ⟨le_of_tendsto_of_tendsto hx' hyu (.of_forall fun n => (hr n).1 i |>.1),
      le_of_tendsto_of_tendsto hyl hx' (.of_forall fun n => (hr n).1 i |>.2)⟩
  · apply Polynomial.funext
    intro t
    have hl := (continuous_weighted_eval N t).continuousAt.tendsto.comp (hy.prodMk_nhds hd)
    have hr' := (continuous_root_eval N t).continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique (hl.congr (fun n => congrArg (Polynomial.eval t) (hr n).2)) hr'

/-- Compact boxes in the existing Weyl-chamber topology. -/
theorem isCompact_tupleBox (N : ℕ) (L U : ℝ) :
    IsCompact {x : Tuple N | ∀ i, x.x i ∈ Icc L U} :=
  (Tuple.isClosedEmbedding_x N).isCompact_preimage (isCompact_pi_infinite fun _ => isCompact_Icc)

private noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]
private theorem eps_tendsto : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def perturbRow {N : ℕ} (y : Tuple (N + 1)) (n : ℕ) : Tuple (N + 1) where
  x i := y.x i - (i.val : ℝ) * eps n
  ordered := by
    intro i j hij
    have h := y.ordered hij
    have hi : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
    nlinarith [eps_pos n]

private theorem perturbRow_strict {N : ℕ} (y : Tuple (N + 1)) (n : ℕ) :
    StrictAnti (perturbRow y n).x := by
  intro i j hij
  have h := y.ordered hij.le
  have hi : (i.val : ℝ) < j.val := by exact_mod_cast hij
  dsimp [perturbRow]
  nlinarith [eps_pos n]

private theorem perturbRow_tendsto {N : ℕ} (y : Tuple (N + 1)) :
    Tendsto (perturbRow y) atTop (𝓝 y) := by
  apply (Tuple.isClosedEmbedding_x (N + 1)).isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (eps_tendsto.const_mul (i.val : ℝ)).const_sub (y.x i)
  simpa only [perturbRow, Function.comp_apply, mul_zero, sub_zero] using h

private noncomputable def perturbWeights {N : ℕ} (d : Fin (N + 1) → ℝ) (n : ℕ)
    (j : Fin (N + 1)) : ℝ := (d j + eps n) / (1 + (N + 1 : ℝ) * eps n)

private theorem perturbWeights_pos {N : ℕ} (d : Fin (N + 1) → ℝ) (hd : ∀ i, 0 ≤ d i)
    (n : ℕ) (j : Fin (N + 1)) : 0 < perturbWeights d n j := by
  unfold perturbWeights
  exact div_pos (add_pos_of_nonneg_of_pos (hd j) (eps_pos n)) (by have := eps_pos n; positivity)

private theorem perturbWeights_sum {N : ℕ} (d : Fin (N + 1) → ℝ) (hd : ∑ i, d i = 1) (n : ℕ) :
    ∑ i, perturbWeights d n i = 1 := by
  unfold perturbWeights
  rw [← Finset.sum_div, Finset.sum_add_distrib, hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact div_self (by have := eps_pos n; positivity)

private theorem perturbWeights_tendsto {N : ℕ} (d : Fin (N + 1) → ℝ) :
    Tendsto (perturbWeights d) atTop (𝓝 d) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (eps_tendsto.const_add (d j)).div
    ((eps_tendsto.const_mul (N + 1 : ℝ)).const_add 1) (by norm_num : (1 : ℝ) + (N + 1 : ℝ) * 0 ≠ 0)
  simpa only [perturbWeights, add_zero, mul_zero, div_one, Pi.div_def] using h

/-- The weighted polynomial has an ordered real-root tuple interlacing the
original top row. Zero weights and repeated top-row entries are allowed. -/
theorem exists_interlacing_roots {N : ℕ} (y : Tuple (N + 1)) (d : Fin (N + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j = 1) :
    ∃ x : Tuple N, Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  classical
  have hh (n : ℕ) := exists_strict_interlacing_roots (perturbRow y n) (perturbRow_strict y n)
    (perturbWeights d n) (perturbWeights_pos d hd n) (perturbWeights_sum d hs n)
  choose xn hxn using hh
  let L := y.x (Fin.last N) - (N + 1 : ℝ)
  let U := y.x 0
  have hbox (n : ℕ) : xn n ∈ {x : Tuple N | ∀ i, x.x i ∈ Icc L U} := by
    intro i
    have hi := (hxn n).1 i
    have hyl := y.ordered (Fin.le_last i.succ)
    have hyu := y.ordered (Fin.zero_le i.castSucc)
    have hiv : (i.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have he := eps_le_one n
    have he0 := (eps_pos n).le
    dsimp [perturbRow] at hi
    simp only [Nat.cast_add, Nat.cast_one] at hi
    have hm := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ i.val + 1 by positivity)
    constructor
    · dsimp [L]
      nlinarith
    · dsimp [U]
      nlinarith
  obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_tupleBox N L U).tendsto_subseq hbox
  refine ⟨x, limit_root_representation (perturbRow_tendsto y |>.comp hφ.tendsto_atTop)
    (perturbWeights_tendsto d |>.comp hφ.tendsto_atTop) hx (fun n => hxn (φ n))⟩

end OV.Orbital
