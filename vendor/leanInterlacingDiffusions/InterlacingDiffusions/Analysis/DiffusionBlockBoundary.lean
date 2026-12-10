module

public import InterlacingDiffusions.Analysis.BrownianBlockBoundary

/-! Coefficient-independent boundary algebra for the actual block determinant.
The cumulative duality derivative and dual speed symmetry are explicit scalar
premises; this module does not derive them from (R) or identify a transition law.
Source: arXiv:1607.07182v3, §5.2 pp53–54, equations preceding Proposition5.4. -/

@[expose] public section
noncomputable section
open Matrix
namespace InterlacingDiffusions

/-- Actual block matrix, allowing arbitrary level sizes and fixed indicator
constants. The literal unequal/equal formulas use `≤` and `<`, respectively. -/
def diffusionBlockMatrix {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) :
    Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
  Matrix.fromBlocks (BlockFormula.A p x xp)
    (fun i j => mhat (yp j) * (F (x i) (yp j) - b i j))
    (BlockFormula.C p mhat y xp) (BlockFormula.D phat y yp)

/-- Actual determinant of the four scalar block entries. No positivity,
regularity, semigroup, or stochastic property is built into this definition. -/
def diffusionBlockDensity {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) : ℝ :=
  (diffusionBlockMatrix b p F phat mhat x xp y yp).det

/-- Literal representation of formula (12); the indicator is non-strict. -/
theorem BlockFormula.unequalDensity_eq_diffusionBlockDensity {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y yp : Fin n → ℝ) :
    BlockFormula.unequalDensity p F phat mhat x xp y yp =
      diffusionBlockDensity (fun i j => if i.val ≤ j.val then 1 else 0)
        p F phat mhat x xp y yp := rfl

/-- Literal representation of formula (18); the indicator is strict. -/
theorem BlockFormula.equalDensity_eq_diffusionBlockDensity {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp y yp : Fin n → ℝ) :
    BlockFormula.equalDensity p F phat mhat x xp y yp =
      diffusionBlockDensity (fun i j => if i.val < j.val then 1 else 0)
        p F phat mhat x xp y yp := rfl

/-- Colliding Y coordinates give identical actual lower rows, for arbitrary
scalar functions and arbitrary fixed indicator constants. -/
theorem diffusionBlockDensity_y_collision {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (i j : Fin ny) (hij : i ≠ j) (hcollision : y i = y j) :
    diffusionBlockDensity b p F phat mhat x xp y yp = 0 := by
  unfold diffusionBlockDensity diffusionBlockMatrix
  apply Matrix.det_zero_of_row_eq
    (show (Sum.inr i : Fin nx ⊕ Fin ny) ≠ Sum.inr j from
      fun h => hij (Sum.inr_injective h))
  funext k
  cases k <;> simp [Matrix.fromBlocks, BlockFormula.C, BlockFormula.D, hcollision]

/-- Genuine reflecting derivative of the actual determinant. Differentiated
cumulative duality and dual speed symmetry are explicit scalar hypotheses. -/
theorem hasDerivAt_diffusionBlockDensity_reflecting {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin nx, DifferentiableAt ℝ (fun r => p r (xp k)) (y j))
    (hF : ∀ k : Fin ny, HasDerivAt (fun r => F r (yp k))
      (-phat (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin ny, phat (yp k) (y j) * mhat (yp k) =
      phat (y j) (yp k) * mhat (y j)) :
    HasDerivAt (fun r => diffusionBlockDensity b p F phat mhat
      (Function.update x i r) xp y yp) 0 (x i) := by
  let M := diffusionBlockMatrix b p F phat mhat x xp y yp
  let R : ℝ → (Fin nx ⊕ Fin ny) → ℝ := fun r =>
    Sum.elim (fun k => p r (xp k))
      (fun k => mhat (yp k) * (F r (yp k) - b i k))
  have hmatrix (r : ℝ) :
      diffusionBlockMatrix b p F phat mhat (Function.update x i r) xp y yp =
        M.updateRow (Sum.inl i) (R r) := by
    ext a c
    cases a with
    | inl a =>
      by_cases ha : a = i
      · subst a
        cases c <;> simp [M, R, diffusionBlockMatrix, Matrix.fromBlocks, BlockFormula.A]
      · cases c <;> simp [M, R, diffusionBlockMatrix, Matrix.fromBlocks, BlockFormula.A, ha]
    | inr a => cases c <;> simp [M, diffusionBlockMatrix, Matrix.fromBlocks]
  have hrow (k : Fin nx ⊕ Fin ny) :
      HasDerivAt (fun r => R r k) ((-mhat (y j)) • M (Sum.inr j) k) (x i) := by
    cases k with
    | inl k =>
      have h := (hp k).hasDerivAt
      have he : (-mhat (y j)) • M (Sum.inr j) (Sum.inl k) =
          deriv (fun r => p r (xp k)) (y j) := by
        simp [M, diffusionBlockMatrix, Matrix.fromBlocks, BlockFormula.C, hm]
      simpa only [he, R, Sum.elim_inl, hxy] using h
    | inr k =>
      have h := ((hF k).sub_const (b i k)).const_mul (mhat (yp k))
      have he : mhat (yp k) * -phat (yp k) (y j) =
          (-mhat (y j)) • M (Sum.inr j) (Sum.inr k) := by
        change mhat (yp k) * -phat (yp k) (y j) =
          -mhat (y j) * phat (y j) (yp k)
        nlinarith [hsym k]
      simpa only [R, Sum.elim_inr, hxy, he] using h
  have hd := hasDerivAt_det_updateRow M (Sum.inl i) R
    ((-mhat (y j)) • M (Sum.inr j)) (x i) hrow
  have hzero : (M.updateRow (Sum.inl i) ((-mhat (y j)) • M (Sum.inr j))).det = 0 := by
    rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero (by simp)]
    simp
  rw [hzero] at hd
  convert hd using 1
  funext r
  exact congrArg Matrix.det (hmatrix r)

/-- Collision killing algebra for the literal unequal-level block formula. -/
theorem BlockFormula.unequalDensity_y_collision {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y yp : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hcollision : y i = y j) :
    BlockFormula.unequalDensity p F phat mhat x xp y yp = 0 := by
  rw [BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  exact diffusionBlockDensity_y_collision _ p F phat mhat x xp y yp i j hij hcollision

/-- Genuine reflecting derivative of the literal unequal-level block formula,
conditional on differentiated cumulative duality and dual speed symmetry. -/
theorem BlockFormula.hasDerivAt_unequalDensity_reflecting {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin (n + 1) → ℝ) (y yp : Fin n → ℝ)
    (i : Fin (n + 1)) (j : Fin n) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin (n + 1), DifferentiableAt ℝ (fun r => p r (xp k)) (y j))
    (hF : ∀ k : Fin n, HasDerivAt (fun r => F r (yp k))
      (-phat (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin n, phat (yp k) (y j) * mhat (yp k) =
      phat (y j) (yp k) * mhat (y j)) :
    HasDerivAt (fun r => BlockFormula.unequalDensity p F phat mhat
      (Function.update x i r) xp y yp) 0 (x i) := by
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity] using
    hasDerivAt_diffusionBlockDensity_reflecting
      (fun i j => if i.val ≤ j.val then 1 else 0)
      p F phat mhat x xp y yp i j hxy hm hp hF hsym

/-- Collision killing algebra for the literal equal-level block formula. -/
theorem BlockFormula.equalDensity_y_collision {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp y yp : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hcollision : y i = y j) :
    BlockFormula.equalDensity p F phat mhat x xp y yp = 0 := by
  rw [BlockFormula.equalDensity_eq_diffusionBlockDensity]
  exact diffusionBlockDensity_y_collision _ p F phat mhat x xp y yp i j hij hcollision

/-- Genuine reflecting derivative of the literal equal-level block formula,
conditional on differentiated cumulative duality and dual speed symmetry. -/
theorem BlockFormula.hasDerivAt_equalDensity_reflecting {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp y yp : Fin n → ℝ)
    (i : Fin n) (j : Fin n) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin n, DifferentiableAt ℝ (fun r => p r (xp k)) (y j))
    (hF : ∀ k : Fin n, HasDerivAt (fun r => F r (yp k))
      (-phat (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin n, phat (yp k) (y j) * mhat (yp k) =
      phat (y j) (yp k) * mhat (y j)) :
    HasDerivAt (fun r => BlockFormula.equalDensity p F phat mhat
      (Function.update x i r) xp y yp) 0 (x i) := by
  simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity] using
    hasDerivAt_diffusionBlockDensity_reflecting
      (fun i j => if i.val < j.val then 1 else 0)
      p F phat mhat x xp y yp i j hxy hm hp hF hsym

end InterlacingDiffusions
