module

public import InterlacingDiffusions.Analysis.BrownianBlockProjection

/-! Actual initial-lower-level integration of the signed Brownian block
formula, the analytic calculation behind Proposition 2.16. No positivity or
reflected-process transition-law identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal

namespace InterlacingDiffusions

private theorem block_det_rows_expansion {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) :
    M.det = ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem integrable_det_fromRows_pi {m p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : Fin p → (Fin m ⊕ Fin p) → ℝ → ℝ)
    (R : Matrix (Fin m) (Fin m ⊕ Fin p) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun u : Fin p → ℝ =>
      (Matrix.fromRows R (Matrix.of (fun i j => f i j (u i)))).det) (Measure.pi μ) := by
  simp_rw [block_det_rows_expansion, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  apply integrable_finsetSum
  intro σ hσ
  exact ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _

set_option backward.isDefEq.respectTransparency false in
private theorem integral_det_fromRows_pi {m p : ℕ} (μ : Fin p → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : Fin p → (Fin m ⊕ Fin p) → ℝ → ℝ)
    (R : Matrix (Fin m) (Fin m ⊕ Fin p) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ u : Fin p → ℝ,
      (Matrix.fromRows R (Matrix.of (fun i j => f i j (u i)))).det ∂Measure.pi μ) =
      (Matrix.fromRows R (Matrix.of (fun i j => ∫ a, f i j a ∂μ i))).det := by
  simp_rw [block_det_rows_expansion, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [integral_finsetSum _ (fun σ _ =>
    ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _)]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]

private def rowDifferenceMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i j => (if i.castSucc = j then 1 else 0) - (if i.succ = j then 1 else 0))

private theorem rowDifferenceMatrix_mul {n : ℕ} {α : Type*} (A : Matrix (Fin (n + 1)) α ℝ) :
    rowDifferenceMatrix n * A = Matrix.of (fun i j => A i.castSucc j - A i.succ j) := by
  ext i j
  simp [Matrix.mul_apply, rowDifferenceMatrix, sub_mul, Finset.sum_sub_distrib]

private theorem rowDifferenceMatrix_step (n : ℕ) :
    rowDifferenceMatrix n * interlacingStep n = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [rowDifferenceMatrix_mul]
  ext i j
  simp only [Matrix.of_apply, interlacingStep, Fin.val_castSucc, Fin.val_succ, Matrix.one_apply]
  by_cases heq : i = j
  · subst j
    simp
  · have hval : i.val ≠ j.val := fun h => heq (Fin.ext h)
    by_cases hle : i.val ≤ j.val
    · have hsucc : i.val + 1 ≤ j.val := by omega
      simp only [ite_eq_left hle, ite_eq_left hsucc, ite_eq_right heq, sub_self]
    · have hsucc : ¬i.val + 1 ≤ j.val := by omega
      simp only [ite_eq_right hle, ite_eq_right hsucc, ite_eq_right heq, sub_self]

/-- Genuine finite block algebra for initial-Y integration. -/
theorem det_integrated_initialY_block {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (F : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    (Matrix.fromBlocks A (F - interlacingStep n)
      (Matrix.of (fun (i : Fin n) (j : Fin (n + 1)) => A i.castSucc j - A i.succ j))
      (Matrix.of (fun i j : Fin n => F i.castSucc j - F i.succ j))).det = A.det := by
  let R := rowDifferenceMatrix n
  let M := Matrix.fromBlocks A (F - interlacingStep n) (R * A) (R * F)
  let E := Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 (-R)
    (1 : Matrix (Fin n) (Fin n) ℝ)
  have hE : E.det = 1 := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hEM : E * M = Matrix.fromBlocks A (F - interlacingStep n) 0 (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp [E, M]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    rw [Matrix.mul_sub]
    have hR : R * interlacingStep n = 1 := rowDifferenceMatrix_step n
    rw [hR]
    abel
  have h := congrArg Matrix.det hEM
  rw [Matrix.det_mul, hE, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h
  simpa only [M, R, rowDifferenceMatrix_mul] using h

private theorem gaussianC_antisymm {v : ℝ≥0} (hv : v ≠ 0) (a u : ℝ) :
    gaussianC v a u = -gaussianC v u a := by
  rw [gaussianC_eq hv, gaussianC_eq hv, gaussianPDFReal_comm v u a]
  ring

private theorem integrable_gaussianC_mean {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    Integrable (fun a : ℝ => gaussianC v a u) volume := by
  apply ((integrable_gaussianC hv u).neg).congr
  exact Filter.Eventually.of_forall (fun a => (gaussianC_antisymm hv a u).symm)

private theorem integral_gaussianC_mean_Icc {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ r in Set.Icc a b, gaussianC v r u) = gaussianPDFReal a v u - gaussianPDFReal b v u := by
  simp_rw [gaussianC_antisymm hv _ u]
  rw [integral_neg, integral_gaussianC_Icc hv u hab,
    gaussianPDFReal_comm v u b, gaussianPDFReal_comm v u a]
  ring

private def initialYFunction {n : ℕ} (v : ℝ≥0) (xp : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    Fin n → (Fin (n + 1) ⊕ Fin n) → ℝ → ℝ := fun _i =>
  Sum.elim (fun j a => gaussianC v a (xp j)) (fun j a => gaussianPDFReal a v (z j))

private def initialYTopRows {n : ℕ} (v : ℝ≥0) (x xp : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromCols (BlockFormula.A (fun a b => gaussianPDFReal a v b) x xp)
    (BlockFormula.BUnequal (gaussianCDF v) (fun _ => 1) x z)

private theorem brownianBlockDensity_eq_initialY {n : ℕ} (v : ℝ≥0)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    brownianBlockDensity v x xp y z =
      (Matrix.fromRows (initialYTopRows v x xp z)
        (Matrix.of (fun i j => initialYFunction v xp z i j (y i)))).det := by
  unfold brownianBlockDensity BlockFormula.unequalDensity
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromCols, Matrix.fromRows, initialYTopRows, initialYFunction,
      BlockFormula.C, BlockFormula.D, gaussianC] <;> rfl

private theorem initialYFunction_integrable {n : ℕ} (x xp : Fin (n + 1) → ℝ)
    (z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) (j : Fin (n + 1) ⊕ Fin n) :
    Integrable (initialYFunction v xp z i j)
      (volume.restrict (Set.Icc (lower x i) (upper x i))) := by
  cases j with
  | inl j => exact (integrable_gaussianC_mean hv (xp j)).restrict
  | inr j =>
    apply ((integrable_gaussianPDFReal (z j) v).restrict).congr
    exact Filter.Eventually.of_forall (fun a => gaussianPDFReal_comm v (z j) a)

/-- Actual integrability of the signed block determinant over its initial
lower-level coordinate box. -/
theorem integrableOn_brownianBlockDensity_initialY {n : ℕ}
    (x xp : Fin (n + 1) → ℝ) (z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IntegrableOn (fun y => brownianBlockDensity v x xp y z) (fibre x) volume := by
  simp_rw [brownianBlockDensity_eq_initialY]
  unfold IntegrableOn fibre
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integrable_det_fromRows_pi
    (fun i : Fin n => volume.restrict (Set.Icc (lower x i) (upper x i)))
    (initialYFunction v xp z) (initialYTopRows v x xp z) (initialYFunction_integrable x xp z hv)

/-- Actual initial-Y integration of the literal signed Brownian block formula.
This verifies the analytic block-link intertwining calculation without
assuming a transition-law interpretation of the block determinant. -/
theorem integral_brownianBlockDensity_initialY {n : ℕ}
    (x xp : Fin (n + 1) → ℝ) (z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hx : StrictMono x) :
    (∫ y : Fin n → ℝ in fibre x, brownianBlockDensity v x xp y z) =
      determinantKernel (fun a b => gaussianPDFReal a v b) x xp := by
  simp_rw [brownianBlockDensity_eq_initialY]
  unfold fibre
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rw [integral_det_fromRows_pi
    (fun i : Fin n => volume.restrict (Set.Icc (lower x i) (upper x i)))
    (initialYFunction v xp z) (initialYTopRows v x xp z) (initialYFunction_integrable x xp z hv)]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (fun i j => gaussianPDFReal (x i) v (xp j))
  let F : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of (fun i j => gaussianCDF v (x i) (z j))
  have htop : initialYTopRows v x xp z = Matrix.fromCols A (F - interlacingStep n) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j =>
      change (1 : ℝ) * (gaussianCDF v (x i) (z j) - (if i.val ≤ j.val then 1 else 0)) =
        gaussianCDF v (x i) (z j) - (if i.val ≤ j.val then 1 else 0)
      ring
  have hbottom : Matrix.of (fun i j => ∫ a in Set.Icc (lower x i) (upper x i),
      initialYFunction v xp z i j a) =
      Matrix.fromCols (Matrix.of (fun (i : Fin n) (j : Fin (n + 1)) => A i.castSucc j - A i.succ j))
        (Matrix.of (fun i j : Fin n => F i.castSucc j - F i.succ j)) := by
    ext i j
    cases j with
    | inl j => exact integral_gaussianC_mean_Icc hv (xp j) (lower_le_upper hx.monotone i)
    | inr j => exact integral_gaussianPDFReal_Icc (z j) (lower_le_upper hx.monotone i)
  rw [htop, hbottom, Matrix.fromRows_fromCols_eq_fromBlocks]
  exact det_integrated_initialY_block A F

end InterlacingDiffusions
