module

public import InterlacingDiffusions.Analysis.DiffusionBlockBoundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Initial-Y weighted integration of the actual diffusion block determinant.
Source: arXiv:1607.07182v3 equation(24), Proposition2.16, p15. Finite-interval
regularity, scalar duality differentiation and speed symmetry remain explicit
hypotheses. No (R)/(BC) consequence or transition-law identification is asserted. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Finset Set
open scoped BigOperators
namespace InterlacingDiffusions

/-- Actual weighted lower entries, before any inverse-speed cancellation.
The row index allows each Y coordinate to use its own integration measure. -/
def diffusionProjectionLowerRows {nx ny : ℕ}
    (p phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) :
    Fin ny → (Fin nx ⊕ Fin ny) → ℝ → ℝ :=
  fun _ k u => Sum.elim
    (fun j => mhat u * (-(mhat u)⁻¹ * deriv (fun r => p r (xp j)) u))
    (fun j => mhat u * phat u (yp j)) k

/-- The unchanged actual upper rows for weighted initial-Y integration. -/
def diffusionProjectionUpperRows {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (yp : Fin ny → ℝ) :
    Matrix (Fin nx) (Fin nx ⊕ Fin ny) ℝ :=
  Matrix.fromCols (BlockFormula.A p x xp)
    (fun i j => mhat (yp j) * (F (x i) (yp j) - b i j))

private theorem projection_det_rows_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) :
    M.det = ∑ σ : Equiv.Perm I,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Entrywise integrable variable lower rows give an integrable determinant,
with all upper rows fixed. This extends the checked partial-column argument. -/
theorem integrable_det_fromRows_pi {nx ny : ℕ} (μ : Fin ny → Measure ℝ)
    [∀ i, SigmaFinite (μ i)]
    (L : Matrix (Fin nx) (Fin nx ⊕ Fin ny) ℝ)
    (f : Fin ny → (Fin nx ⊕ Fin ny) → ℝ → ℝ)
    (hf : ∀ i k, Integrable (f i k) (μ i)) :
    Integrable (fun y : Fin ny → ℝ =>
      (Matrix.fromRows L (Matrix.of (fun i k => f i k (y i)))).det) (Measure.pi μ) := by
  simp_rw [projection_det_rows_expansion, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  apply integrable_finsetSum
  intro σ _
  exact ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _

set_option backward.isDefEq.respectTransparency false in
/-- Genuine partial-row determinant integration over independent measures.
Only the individual variable entries are assumed integrable. -/
theorem integral_det_fromRows_pi {nx ny : ℕ} (μ : Fin ny → Measure ℝ)
    [∀ i, SigmaFinite (μ i)]
    (L : Matrix (Fin nx) (Fin nx ⊕ Fin ny) ℝ)
    (f : Fin ny → (Fin nx ⊕ Fin ny) → ℝ → ℝ)
    (hf : ∀ i k, Integrable (f i k) (μ i)) :
    (∫ y : Fin ny → ℝ,
      (Matrix.fromRows L (Matrix.of (fun i k => f i k (y i)))).det ∂Measure.pi μ) =
      (Matrix.fromRows L (Matrix.of (fun i k => ∫ u, f i k u ∂μ i))).det := by
  simp_rw [projection_det_rows_expansion, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [integral_finsetSum _ (fun σ _ =>
    ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _)]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]

/-- Multiplying the actual lower determinant rows by their source speeds is
exactly multiplication by the product speed weight, even at zero speeds. -/
theorem weighted_diffusionBlockDensity_eq_fromRows {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) :
    (∏ i, mhat (y i)) * diffusionBlockDensity b p F phat mhat x xp y yp =
      (Matrix.fromRows (diffusionProjectionUpperRows b p F mhat x xp yp)
        (Matrix.of (fun i k => diffusionProjectionLowerRows p phat mhat xp yp i k (y i)))).det := by
  let v : (Fin nx ⊕ Fin ny) → ℝ := Sum.elim (fun _ => 1) (fun i => mhat (y i))
  have h := Matrix.det_mul_column v (diffusionBlockMatrix b p F phat mhat x xp y yp)
  have hv : (∏ k, v k) = ∏ i, mhat (y i) := by
    simp [v, Fintype.prod_sum_type]
  rw [hv] at h
  rw [diffusionBlockDensity, ← h]
  apply congrArg Matrix.det
  ext i k
  cases i <;> cases k <;>
    simp [v, diffusionProjectionUpperRows, diffusionProjectionLowerRows,
      diffusionBlockMatrix, Matrix.fromRows, Matrix.fromCols, Matrix.fromBlocks, Matrix.of_apply,
      BlockFormula.A, BlockFormula.C, BlockFormula.D]
  all_goals rfl

/-- Weighted actual block density is integrable over a finite coordinate
rectangle whenever each actual weighted lower entry is integrable there. -/
theorem integrableOn_weighted_diffusionBlockDensity_rectangle {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (yp a c : Fin ny → ℝ)
    (hf : ∀ i k, IntegrableOn (diffusionProjectionLowerRows p phat mhat xp yp i k)
      (Icc (a i) (c i)) volume) :
    IntegrableOn (fun y : Fin ny → ℝ =>
      (∏ i, mhat (y i)) * diffusionBlockDensity b p F phat mhat x xp y yp) (Icc a c) volume := by
  simp_rw [weighted_diffusionBlockDensity_eq_fromRows]
  unfold IntegrableOn
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integrable_det_fromRows_pi _ _ _ hf

/-- Finite-rectangle integration of the actual weighted block determinant.
The upper entries stay unchanged; each lower entry is genuinely integrated. -/
theorem integral_weighted_diffusionBlockDensity_rectangle {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (yp a c : Fin ny → ℝ)
    (hf : ∀ i k, IntegrableOn (diffusionProjectionLowerRows p phat mhat xp yp i k)
      (Icc (a i) (c i)) volume) :
    (∫ y : Fin ny → ℝ in Icc a c,
      (∏ i, mhat (y i)) * diffusionBlockDensity b p F phat mhat x xp y yp) =
      (Matrix.fromRows (diffusionProjectionUpperRows b p F mhat x xp yp)
        (Matrix.of (fun i k => ∫ u in Icc (a i) (c i),
          diffusionProjectionLowerRows p phat mhat xp yp i k u))).det := by
  simp_rw [weighted_diffusionBlockDensity_eq_fromRows]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_det_fromRows_pi _ _ _ hf

private def projectionRowDifference (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun i j => (if j = i.castSucc then 1 else 0) - if j = i.succ then 1 else 0

private theorem projectionRowDifference_mul {n k : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    projectionRowDifference n * A = fun i j => A i.castSucc j - A i.succ j := by
  ext i j
  simp [Matrix.mul_apply, projectionRowDifference, sub_mul, Finset.sum_sub_distrib]

/-- Finite algebra behind the initial-Y weighted projection. Consecutive
upper row differences in the lower blocks leave precisely the terminal speed
product times the upper determinant. No determinant integral is assumed. -/
theorem det_diffusionBlock_consecutive_rows {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : Matrix (Fin (n + 1)) (Fin n) ℝ) (w : Fin n → ℝ) :
    (Matrix.fromBlocks A
      (fun i j => w j * (U i j - if i.val ≤ j.val then 1 else 0))
      (fun i j => A i.castSucc j - A i.succ j)
      (fun i j => w j * (U i.castSucc j - U i.succ j))).det =
      (∏ j, w j) * A.det := by
  let B : Matrix (Fin (n + 1)) (Fin n) ℝ :=
    fun i j => w j * (U i j - if i.val ≤ j.val then 1 else 0)
  let C : Matrix (Fin n) (Fin (n + 1)) ℝ :=
    fun i j => A i.castSucc j - A i.succ j
  let D : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => w j * (U i.castSucc j - U i.succ j)
  let E := Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0
    (-projectionRowDifference n) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hE : E.det = 1 := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hbottom : -(projectionRowDifference n * B) + D = Matrix.diagonal w := by
    rw [projectionRowDifference_mul]
    ext i j
    change -(B i.castSucc j - B i.succ j) + D i j = (Matrix.diagonal w) i j
    dsimp [B, D]
    by_cases hij : i = j
    · subst j
      simp
      ring
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hle : i.val ≤ j.val
      · have hle' : i.val + 1 ≤ j.val := by omega
        simp [hij, hle, hle']
        ring
      · have hle' : ¬i.val + 1 ≤ j.val := by omega
        simp [hij, hle, hle']
        ring
  have hmul : E * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (Matrix.diagonal w) := by
    dsimp [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul]
    rw [hbottom, projectionRowDifference_mul]
    change Matrix.fromBlocks A B (-C + C) (Matrix.diagonal w) = _
    rw [neg_add_cancel]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hE, one_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal, mul_comm] at hdet
  exact hdet

end InterlacingDiffusions
