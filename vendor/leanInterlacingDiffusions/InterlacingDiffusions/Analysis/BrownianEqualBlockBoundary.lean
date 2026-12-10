module

public import InterlacingDiffusions.Analysis.BrownianBlockBoundary
public import InterlacingDiffusions.Analysis.BrownianEqualBlockProjection
public import InterlacingDiffusions.Reflection.BoundaryIntegral

/-! Actual reflecting and killing boundary identities for the signed equal-size
Brownian block formula (18), with the strict `j > i` cumulative indicator.
The proof uses actual derivatives and repeated determinant rows, as in the
unequal-size boundary module. No transition-law identification is asserted. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace InterlacingDiffusions

/-- A Y collision gives repeated lower rows in the literal signed block
determinant. No restriction on X or the terminal coordinates is needed. -/
theorem brownianEqualBlockDensity_y_collision {n : ℕ} (v : ℝ≥0)
    (x xp : Fin n → ℝ) (y z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hcollision : y i = y j) :
    brownianEqualBlockDensity v x xp y z = 0 := by
  unfold brownianEqualBlockDensity BlockFormula.equalDensity
  apply Matrix.det_zero_of_row_eq
    (show (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j by exact fun h => hij (Sum.inr_injective h))
  funext k
  cases k <;> simp [BlockFormula.C, BlockFormula.D, hcollision]

/-- Genuine differentiability and the reflecting Neumann identity for a
contact between the upper and lower levels in the signed Brownian block density. -/
theorem hasDerivAt_brownianEqualBlockDensity_reflecting {n : ℕ}
    (x xp : Fin n → ℝ) (y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) (j : Fin n) (hxy : x i = y j) :
    HasDerivAt (fun r => brownianEqualBlockDensity v (Function.update x i r) xp y z) 0 (x i) := by
  let M := Matrix.fromBlocks
    (BlockFormula.A (fun a b => gaussianPDFReal a v b) x xp)
    (BlockFormula.BEqual (gaussianCDF v) (fun _ => 1) x z)
    (BlockFormula.C (fun a b => gaussianPDFReal a v b) (fun _ => 1) y xp)
    (BlockFormula.D (fun a b => gaussianPDFReal a v b) y z)
  let R : ℝ → (Fin n ⊕ Fin n) → ℝ := fun r =>
    Sum.elim (fun k => gaussianPDFReal r v (xp k))
      (fun k => gaussianCDF v r (z k) - if i.val < k.val then 1 else 0)
  have hmatrix (r : ℝ) :
      Matrix.fromBlocks
        (BlockFormula.A (fun a b => gaussianPDFReal a v b) (Function.update x i r) xp)
        (BlockFormula.BEqual (gaussianCDF v) (fun _ => 1) (Function.update x i r) z)
        (BlockFormula.C (fun a b => gaussianPDFReal a v b) (fun _ => 1) y xp)
        (BlockFormula.D (fun a b => gaussianPDFReal a v b) y z) =
        M.updateRow (Sum.inl i) (R r) := by
    ext a b
    cases a with
    | inl a =>
      by_cases ha : a = i
      · subst a
        cases b <;> simp [M, R, BlockFormula.A, BlockFormula.BEqual]
      · cases b <;> simp [M, R, BlockFormula.A, BlockFormula.BEqual, ha]
    | inr a => cases b <;> simp [M, BlockFormula.C, BlockFormula.D]
  have hrow (k : Fin n ⊕ Fin n) :
      HasDerivAt (fun r => R r k) (-M (Sum.inr j) k) (x i) := by
    cases k with
    | inl k =>
      have h := hasDerivAt_gaussianPDFReal_mean hv (y j) (xp k)
      simpa [R, M, BlockFormula.C, hxy, h.deriv] using h
    | inr k =>
      have h := (hasDerivAt_gaussianCDF_mean hv (x i) (z k)).sub_const
        (if i.val < k.val then 1 else 0)
      simpa [R, M, BlockFormula.D, hxy] using h
  have hd := hasDerivAt_det_updateRow M (Sum.inl i) R (-M (Sum.inr j)) (x i) hrow
  have hzero : (M.updateRow (Sum.inl i) (-M (Sum.inr j))).det = 0 := by
    rw [show (-M (Sum.inr j)) = (-1 : ℝ) • M (Sum.inr j) by ext k; simp,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero (by simp)]
    simp
  rw [hzero] at hd
  convert hd using 1
  funext r
  unfold brownianEqualBlockDensity BlockFormula.equalDensity
  rw [hmatrix]

/-- The actual ambient derivative vanishes at every reflecting contact. -/
theorem deriv_brownianEqualBlockDensity_reflecting {n : ℕ}
    (x xp : Fin n → ℝ) (y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (i : Fin n) (j : Fin n) (hxy : x i = y j) :
    deriv (fun r => brownianEqualBlockDensity v (Function.update x i r) xp y z) (x i) = 0 :=
  (hasDerivAt_brownianEqualBlockDensity_reflecting x xp y z hv i j hxy).deriv

/-- Actual regulator boundary cancellation on a compact prefix. Variance is
nonzero only on the integration prefix, and contact is with respect to the
actual restricted Stieltjes measure. No terminal-time limit is inferred. -/
theorem brownianBlockDensity_regulator_integral_eq_zero {n : ℕ} (k : StieltjesFunction ℝ≥0) (v : ℝ≥0 → ℝ≥0) (X : ℝ≥0 → Fin (n + 1) → ℝ) (Y : ℝ≥0 → Fin n → ℝ)
    (xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ) (i : Fin (n + 1)) (j : Fin n) (a b : ℝ≥0)
    (hv : ∀ t ∈ Icc a b, v t ≠ 0)
    (hcontact : ∀ᵐ t ∂k.measure.restrict (Icc a b), X t i = Y t j) :
    (∫ t in Icc a b, deriv (fun u => brownianBlockDensity (v t) (Function.update (X t) i u) xp (Y t) yp)
      (X t i) ∂k.measure) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc, hcontact] with t ht hc
  exact deriv_brownianBlockDensity_reflecting (X t) xp (Y t) yp (hv t ht) i j hc

/-- The actual lower pushing measure cancels the Brownian source derivative
when the selected Y coordinate is the actual lower wall on the prefix. -/
theorem Reflection.TwoWallSolution.brownianBlockDensity_lower_integral_eq_zero
    {n : ℕ} {z l r : C(ℝ≥0, ℝ)} (S : Reflection.TwoWallSolution z l r) (v : ℝ≥0 → ℝ≥0) (X : ℝ≥0 → Fin (n + 1) → ℝ) (Y : ℝ≥0 → Fin n → ℝ)
    (xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ) (i : Fin (n + 1)) (j : Fin n) (a b : ℝ≥0)
    (hv : ∀ t ∈ Icc a b, v t ≠ 0)
    (hX : ∀ t ∈ Icc a b, X t i = S.path t)
    (hY : ∀ t ∈ Icc a b, Y t j = l t) :
    (∫ t in Icc a b, deriv (fun u => brownianBlockDensity (v t) (Function.update (X t) i u) xp (Y t) yp)
      (X t i) ∂S.lowerPush.measure) = 0 := by
  apply brownianBlockDensity_regulator_integral_eq_zero S.lowerPush v X Y xp yp i j a b hv
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae S.ae_lower_contact]
    with t ht hc
  rw [hX t ht, hY t ht]
  exact hc

/-- The actual upper pushing measure cancels the Brownian source derivative
when the selected Y coordinate is the actual upper wall on the prefix. -/
theorem Reflection.TwoWallSolution.brownianBlockDensity_upper_integral_eq_zero
    {n : ℕ} {z l r : C(ℝ≥0, ℝ)} (S : Reflection.TwoWallSolution z l r) (v : ℝ≥0 → ℝ≥0) (X : ℝ≥0 → Fin (n + 1) → ℝ) (Y : ℝ≥0 → Fin n → ℝ)
    (xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ) (i : Fin (n + 1)) (j : Fin n) (a b : ℝ≥0)
    (hv : ∀ t ∈ Icc a b, v t ≠ 0)
    (hX : ∀ t ∈ Icc a b, X t i = S.path t)
    (hY : ∀ t ∈ Icc a b, Y t j = r t) :
    (∫ t in Icc a b, deriv (fun u => brownianBlockDensity (v t) (Function.update (X t) i u) xp (Y t) yp)
      (X t i) ∂S.upperPush.measure) = 0 := by
  apply brownianBlockDensity_regulator_integral_eq_zero S.upperPush v X Y xp yp i j a b hv
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae S.ae_upper_contact]
    with t ht hc
  rw [hX t ht, hY t ht]
  exact hc

/-- Actual regulator boundary cancellation on a compact prefix. Variance is
nonzero only on the integration prefix, and contact is with respect to the
actual restricted Stieltjes measure. No terminal-time limit is inferred. -/
theorem brownianEqualBlockDensity_regulator_integral_eq_zero {n : ℕ} (k : StieltjesFunction ℝ≥0) (v : ℝ≥0 → ℝ≥0) (X : ℝ≥0 → Fin n → ℝ) (Y : ℝ≥0 → Fin n → ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ) (i : Fin n) (j : Fin n) (a b : ℝ≥0)
    (hv : ∀ t ∈ Icc a b, v t ≠ 0)
    (hcontact : ∀ᵐ t ∂k.measure.restrict (Icc a b), X t i = Y t j) :
    (∫ t in Icc a b, deriv (fun u => brownianEqualBlockDensity (v t) (Function.update (X t) i u) xp (Y t) yp)
      (X t i) ∂k.measure) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc, hcontact] with t ht hc
  exact deriv_brownianEqualBlockDensity_reflecting (X t) xp (Y t) yp (hv t ht) i j hc

/-- The actual lower pushing measure cancels the Brownian source derivative
when the selected Y coordinate is the actual lower wall on the prefix. -/
theorem Reflection.TwoWallSolution.brownianEqualBlockDensity_lower_integral_eq_zero
    {n : ℕ} {z l r : C(ℝ≥0, ℝ)} (S : Reflection.TwoWallSolution z l r) (v : ℝ≥0 → ℝ≥0) (X : ℝ≥0 → Fin n → ℝ) (Y : ℝ≥0 → Fin n → ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ) (i : Fin n) (j : Fin n) (a b : ℝ≥0)
    (hv : ∀ t ∈ Icc a b, v t ≠ 0)
    (hX : ∀ t ∈ Icc a b, X t i = S.path t)
    (hY : ∀ t ∈ Icc a b, Y t j = l t) :
    (∫ t in Icc a b, deriv (fun u => brownianEqualBlockDensity (v t) (Function.update (X t) i u) xp (Y t) yp)
      (X t i) ∂S.lowerPush.measure) = 0 := by
  apply brownianEqualBlockDensity_regulator_integral_eq_zero S.lowerPush v X Y xp yp i j a b hv
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae S.ae_lower_contact]
    with t ht hc
  rw [hX t ht, hY t ht]
  exact hc

/-- The actual upper pushing measure cancels the Brownian source derivative
when the selected Y coordinate is the actual upper wall on the prefix. -/
theorem Reflection.TwoWallSolution.brownianEqualBlockDensity_upper_integral_eq_zero
    {n : ℕ} {z l r : C(ℝ≥0, ℝ)} (S : Reflection.TwoWallSolution z l r) (v : ℝ≥0 → ℝ≥0) (X : ℝ≥0 → Fin n → ℝ) (Y : ℝ≥0 → Fin n → ℝ)
    (xp : Fin n → ℝ) (yp : Fin n → ℝ) (i : Fin n) (j : Fin n) (a b : ℝ≥0)
    (hv : ∀ t ∈ Icc a b, v t ≠ 0)
    (hX : ∀ t ∈ Icc a b, X t i = S.path t)
    (hY : ∀ t ∈ Icc a b, Y t j = r t) :
    (∫ t in Icc a b, deriv (fun u => brownianEqualBlockDensity (v t) (Function.update (X t) i u) xp (Y t) yp)
      (X t i) ∂S.upperPush.measure) = 0 := by
  apply brownianEqualBlockDensity_regulator_integral_eq_zero S.upperPush v X Y xp yp i j a b hv
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae S.ae_upper_contact]
    with t ht hc
  rw [hX t ht, hY t ht]
  exact hc

end InterlacingDiffusions
