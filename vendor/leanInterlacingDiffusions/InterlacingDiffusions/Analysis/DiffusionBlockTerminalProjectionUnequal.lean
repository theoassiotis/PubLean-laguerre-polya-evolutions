module

public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection

/-! Terminal-X projection of the actual unequal-size determinant, formula(12)
and Proposition2.10 of arXiv:1607.07182v3. Scalar analytic and endpoint inputs
remain explicit; this is a signed interior-density identity. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
namespace InterlacingDiffusions

/-- Actual integrability on the unequal inverse fibre for interior measure. -/
theorem integrableOn_diffusionUnequalDensity_terminal {n : ℕ}
    (I : Set ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (hp : ∀ i, Integrable (p (x i)) (volume.restrict I))
    (hC : ∀ i, Integrable (diffusionTerminalC p mhat (y i)) (volume.restrict I)) :
    IntegrableOn (fun xp => BlockFormula.unequalDensity p F phat mhat x xp y z)
      (inverseFibre z) (Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)) := by
  simp_rw [BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  unfold IntegrableOn
  rw [inverseFibre_eq_pi, Measure.restrict_pi_pi]
  exact integrable_diffusionBlockDensity_terminal _ _ p F phat mhat x y z
    (fun i _ => (hp i).restrict) (fun i _ => (hC i).restrict)

set_option backward.isDefEq.respectTransparency false in
/-- The actual unequal-size signed diffusion block projects onto the dual
interior determinant. No endpoint atom or transition-law conclusion is made. -/
theorem integral_diffusionUnequalDensity_terminal {n : ℕ}
    (I : Set ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (hz : Monotone z) (hI : ∀ j, z j ∈ I)
    (hp : ∀ i, DiffusionTerminalCDFData I (p (x i)) (F (x i)) 1)
    (hC : ∀ i, DiffusionTerminalCDFData I (diffusionTerminalC p mhat (y i))
      (diffusionTerminalPrimitive F mhat (y i)) 0)
    (hm : ∀ i, mhat (y i) ≠ 0)
    (hderiv : ∀ i j, deriv (fun r => F r (z j)) (y i) = -phat (z j) (y i))
    (hsym : ∀ i j, phat (z j) (y i) * mhat (z j) = phat (y i) (z j) * mhat (y i)) :
    (∫ xp in inverseFibre z, BlockFormula.unequalDensity p F phat mhat x xp y z
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict I)) = determinantKernel phat y z := by
  simp_rw [BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  rw [inverseFibre_eq_pi, Measure.restrict_pi_pi]
  rw [integral_diffusionBlockDensity_terminal
    (fun j => (volume.restrict I).restrict (inverseFibreInterval z j))
    (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat x y z
    (fun i _ => (hp i).integrable.restrict) (fun i _ => (hC i).integrable.restrict)]
  let U : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of (fun i j => F (x i) (z j))
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => diffusionTerminalPrimitive F mhat (y i) (z j))
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => mhat (z j) * G i j)
  have hW : W = BlockFormula.D phat y z := by
    ext i j
    exact diffusionTerminalPrimitive_speed F phat mhat (y i) (z j) (hm i) (hderiv i j) (hsym i j)
  have hleft : Matrix.of (fun i j => ∫ u in inverseFibreInterval z j,
      diffusionTerminalColumns p mhat x y i j u ∂volume.restrict I) =
      Matrix.fromRows (columnDifferences (Matrix.of (fun i => Fin.snoc (U i) 1)))
        (columnDifferences (Matrix.of (fun i => Fin.snoc (G i) 0))) := by
    ext i j
    cases i with
    | inl i => exact (hp i).inverse_interval z hz hI j
    | inr i => exact (hC i).inverse_interval z hz hI j
  have hright : diffusionTerminalFixedColumns
      (fun i j => if i.val ≤ j.val then 1 else 0) F phat mhat x y z =
      Matrix.fromRows (Matrix.of (fun i j => mhat (z j) * (U i j - interlacingStep n i j))) W := by
    rw [hW]
    rfl
  rw [hleft, hright, Matrix.fromCols_fromRows_eq_fromBlocks]
  rw [det_integrated_diffusion_block U G (fun j => mhat (z j))]
  change W.det = _
  rw [hW]
  rfl

end InterlacingDiffusions
