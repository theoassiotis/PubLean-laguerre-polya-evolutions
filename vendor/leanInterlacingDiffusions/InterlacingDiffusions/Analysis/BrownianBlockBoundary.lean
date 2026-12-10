module

public import InterlacingDiffusions.Analysis.BrownianBlockProjection
public import InterlacingDiffusions.Analysis.GaussianCDFDerivative
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Actual reflecting and killing boundary identities for the signed Brownian
block formula. No stochastic boundary-condition or SDE identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace InterlacingDiffusions

/-- Differentiate an actual determinant when just one row varies. The row
functional is genuinely continuous and linear, so no totalized-derivative
convention is used to infer differentiability. -/
theorem hasDerivAt_det_updateRow {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) (R : ℝ → I → ℝ) (R' : I → ℝ) (a : ℝ)
    (hR : ∀ j, HasDerivAt (fun r => R r j) (R' j) a) :
    HasDerivAt (fun r => (M.updateRow i (R r)).det) (M.updateRow i R').det a := by
  let L : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => (M.updateRow i u).det
      map_add' := fun u v => Matrix.det_updateRow_add M i u v
      map_smul' := fun c u => Matrix.det_updateRow_smul M i c u }
  let LC : (I → ℝ) →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  exact LC.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_pi.mpr hR)

/-- A Y collision gives repeated lower rows in the literal signed block
determinant. No restriction on X or the terminal coordinates is needed. -/
theorem brownianBlockDensity_y_collision {n : ℕ} (v : ℝ≥0)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hcollision : y i = y j) :
    brownianBlockDensity v x xp y z = 0 := by
  unfold brownianBlockDensity BlockFormula.unequalDensity
  apply Matrix.det_zero_of_row_eq
    (show (Sum.inr i : Fin (n + 1) ⊕ Fin n) ≠ Sum.inr j by exact fun h => hij (Sum.inr_injective h))
  funext k
  cases k <;> simp [BlockFormula.C, BlockFormula.D, hcollision]

/-- Genuine differentiability and the reflecting Neumann identity for a
contact between the upper and lower levels in the signed Brownian block density. -/
theorem hasDerivAt_brownianBlockDensity_reflecting {n : ℕ}
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin (n + 1)) (j : Fin n) (hxy : x i = y j) :
    HasDerivAt (fun r => brownianBlockDensity v (Function.update x i r) xp y z) 0 (x i) := by
  let M := Matrix.fromBlocks
    (BlockFormula.A (fun a b => gaussianPDFReal a v b) x xp)
    (BlockFormula.BUnequal (gaussianCDF v) (fun _ => 1) x z)
    (BlockFormula.C (fun a b => gaussianPDFReal a v b) (fun _ => 1) y xp)
    (BlockFormula.D (fun a b => gaussianPDFReal a v b) y z)
  let R : ℝ → (Fin (n + 1) ⊕ Fin n) → ℝ := fun r =>
    Sum.elim (fun k => gaussianPDFReal r v (xp k))
      (fun k => gaussianCDF v r (z k) - if i.val ≤ k.val then 1 else 0)
  have hmatrix (r : ℝ) :
      Matrix.fromBlocks
        (BlockFormula.A (fun a b => gaussianPDFReal a v b) (Function.update x i r) xp)
        (BlockFormula.BUnequal (gaussianCDF v) (fun _ => 1) (Function.update x i r) z)
        (BlockFormula.C (fun a b => gaussianPDFReal a v b) (fun _ => 1) y xp)
        (BlockFormula.D (fun a b => gaussianPDFReal a v b) y z) =
        M.updateRow (Sum.inl i) (R r) := by
    ext a b
    cases a with
    | inl a =>
      by_cases ha : a = i
      · subst a
        cases b <;> simp [M, R, BlockFormula.A, BlockFormula.BUnequal]
      · cases b <;> simp [M, R, BlockFormula.A, BlockFormula.BUnequal, ha]
    | inr a => cases b <;> simp [M, BlockFormula.C, BlockFormula.D]
  have hrow (k : Fin (n + 1) ⊕ Fin n) :
      HasDerivAt (fun r => R r k) (-M (Sum.inr j) k) (x i) := by
    cases k with
    | inl k =>
      have h := hasDerivAt_gaussianPDFReal_mean hv (y j) (xp k)
      simpa [R, M, BlockFormula.C, hxy, h.deriv] using h
    | inr k =>
      have h := (hasDerivAt_gaussianCDF_mean hv (x i) (z k)).sub_const
        (if i.val ≤ k.val then 1 else 0)
      simpa [R, M, BlockFormula.D, hxy] using h
  have hd := hasDerivAt_det_updateRow M (Sum.inl i) R (-M (Sum.inr j)) (x i) hrow
  have hzero : (M.updateRow (Sum.inl i) (-M (Sum.inr j))).det = 0 := by
    rw [show (-M (Sum.inr j)) = (-1 : ℝ) • M (Sum.inr j) by ext k; simp,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero (by simp)]
    simp
  rw [hzero] at hd
  convert hd using 1
  funext r
  unfold brownianBlockDensity BlockFormula.unequalDensity
  rw [hmatrix]

/-- The actual ambient derivative vanishes at every reflecting contact. -/
theorem deriv_brownianBlockDensity_reflecting {n : ℕ}
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin (n + 1)) (j : Fin n) (hxy : x i = y j) :
    deriv (fun r => brownianBlockDensity v (Function.update x i r) xp y z) (x i) = 0 :=
  (hasDerivAt_brownianBlockDensity_reflecting x xp y z hv i j hxy).deriv

end InterlacingDiffusions
