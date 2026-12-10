module

public import InterlacingDiffusions.Analysis.DiffusionBlockBoundary
public import InterlacingDiffusions.Analysis.BrownianEqualBlockProjection

/-! General terminal-X projection with named scalar endpoint integral inputs.
Scalar terminal integrals use restricted interior Lebesgue measure. Cumulative
F may include a left endpoint atom in the equal-size convention; the equal
argument does not assume that the interior density has mass one. Projected
phat is the interior killed density, without absorbed endpoint atoms.
Source: arXiv:1607.07182v3, BC(6)–(9), formulas(12),(18), Propositions2.10/2.14. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators
namespace InterlacingDiffusions

/-- Actual scalar C entry from the block formula. -/
def diffusionTerminalC (p : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (y u : ℝ) : ℝ :=
  -(mhat y)⁻¹ * deriv (fun r => p r u) y

/-- Actual source derivative of the cumulative probability, normalized by the
source dual speed. This does not omit any boundary atom already present in F. -/
def diffusionTerminalPrimitive (F : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (y u : ℝ) : ℝ :=
  -(mhat y)⁻¹ * deriv (fun r => F r u) y

/-- Scalar right-tail and middle-interval inputs. These do not impose full
interior mass and hence allow a left absorbing atom included in G. -/
structure DiffusionTerminalRightCDFData (I : Set ℝ) (f G : ℝ → ℝ) (c : ℝ) : Prop where
  integrable : Integrable f (volume.restrict I)
  right : ∀ a ∈ I, (∫ u in Ici a, f u ∂volume.restrict I) = c - G a
  middle : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    (∫ u in Icc a b, f u ∂volume.restrict I) = G b - G a

/-- Additional scalar full-mass and left-tail inputs needed by the unequal
inverse fibre. These are explicit obligations, not consequences asserted of BC. -/
structure DiffusionTerminalCDFData (I : Set ℝ) (f G : ℝ → ℝ) (c : ℝ) : Prop
    extends DiffusionTerminalRightCDFData I f G c where
  full : (∫ u, f u ∂volume.restrict I) = c
  left : ∀ a ∈ I, (∫ u in Iic a, f u ∂volume.restrict I) = G a

/-- Actual varying terminal-X columns, for arbitrary level sizes. -/
def diffusionTerminalColumns {nx ny : ℕ} (p : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    (Fin nx ⊕ Fin ny) → Fin nx → ℝ → ℝ :=
  Sum.elim (fun i _ u => p (x i) u) (fun i _ u => diffusionTerminalC p mhat (y i) u)

/-- Actual fixed terminal-Y columns, retaining arbitrary fixed indicator b. -/
def diffusionTerminalFixedColumns {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y z : Fin ny → ℝ) : Matrix (Fin nx ⊕ Fin ny) (Fin ny) ℝ :=
  Matrix.fromRows (fun i j => mhat (z j) * (F (x i) (z j) - b i j))
    (BlockFormula.D phat y z)

/-- Duality and symmetry identify the speed-weighted actual primitive.
Only the source speed is divided by. -/
theorem diffusionTerminalPrimitive_speed (F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (y z : ℝ) (hm : mhat y ≠ 0)
    (hderiv : deriv (fun r => F r z) y = -phat z y)
    (hsym : phat z y * mhat z = phat y z * mhat y) :
    mhat z * diffusionTerminalPrimitive F mhat y z = phat y z := by
  rw [← BlockFormula.DCDF_eq F phat mhat y z hm hderiv hsym]
  simp [diffusionTerminalPrimitive, BlockFormula.DCDF, div_eq_mul_inv]
  ring

/-- Literal representation by varying terminal-X columns and fixed Y columns. -/
theorem diffusionBlockDensity_eq_terminalColumns {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y z : Fin ny → ℝ) :
    diffusionBlockDensity b p F phat mhat x xp y z =
      (Matrix.fromCols (Matrix.of (fun i j => diffusionTerminalColumns p mhat x y i j (xp j)))
        (diffusionTerminalFixedColumns b F phat mhat x y z)).det := by
  unfold diffusionBlockDensity diffusionBlockMatrix
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.fromCols, Matrix.fromRows, diffusionTerminalColumns,
      diffusionTerminalFixedColumns, diffusionTerminalC, BlockFormula.A, BlockFormula.C] <;> rfl

/-- Integrability of actual terminal-X columns for arbitrary level sizes. -/
theorem integrable_diffusionBlockDensity_terminal {nx ny : ℕ}
    (μ : Fin nx → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y z : Fin ny → ℝ)
    (hp : ∀ i j, Integrable (p (x i)) (μ j))
    (hC : ∀ i j, Integrable (diffusionTerminalC p mhat (y i)) (μ j)) :
    Integrable (fun xp => diffusionBlockDensity b p F phat mhat x xp y z) (Measure.pi μ) := by
  simp_rw [diffusionBlockDensity_eq_terminalColumns]
  apply integrable_det_fromCols_pi
  intro i j
  cases i with
  | inl i => exact hp i j
  | inr i => exact hC i j

/-- Fubini formula integrating the actual terminal-X columns. -/
theorem integral_diffusionBlockDensity_terminal {nx ny : ℕ}
    (μ : Fin nx → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y z : Fin ny → ℝ)
    (hp : ∀ i j, Integrable (p (x i)) (μ j))
    (hC : ∀ i j, Integrable (diffusionTerminalC p mhat (y i)) (μ j)) :
    (∫ xp, diffusionBlockDensity b p F phat mhat x xp y z ∂Measure.pi μ) =
      (Matrix.fromCols (Matrix.of (fun i j => ∫ u, diffusionTerminalColumns p mhat x y i j u ∂μ j))
        (diffusionTerminalFixedColumns b F phat mhat x y z)).det := by
  simp_rw [diffusionBlockDensity_eq_terminalColumns]
  apply integral_det_fromCols_pi
  intro i j
  cases i with
  | inl i => exact hp i j
  | inr i => exact hC i j

/-- Scalar inverse-fibre integral for a restricted interior measure. -/
theorem DiffusionTerminalCDFData.inverse_interval {I : Set ℝ} {f G : ℝ → ℝ} {c : ℝ}
    (h : DiffusionTerminalCDFData I f G c) {n : ℕ}
    (z : Fin n → ℝ) (hz : Monotone z) (hI : ∀ j, z j ∈ I) (j : Fin (n + 1)) :
    (∫ u in inverseFibreInterval z j, f u ∂volume.restrict I) =
      columnDifferences (Matrix.of (fun _i : Unit => Fin.snoc (fun k => G (z k)) c)) () j := by
  cases n with
  | zero =>
    rw [inverseFibreInterval_zero]
    simp only [Measure.restrict_univ, h.full]
    have hj : j = Fin.last 0 := by apply Fin.ext; omega
    subst j
    simp [columnDifferences]
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 by rfl, Fin.snoc_last]
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [inverseFibreInterval_first, h.left _ (hI _)]
      simp [columnDifferences]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [show (Fin.last n).succ = Fin.last (n + 1) by rfl,
          inverseFibreInterval_last, h.right _ (hI _)]
        simp [columnDifferences]
      · rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl,
          inverseFibreInterval_middle, h.middle _ (hI _) _ (hI _) (hz k.castSucc_lt_succ.le)]
        simp [columnDifferences]
        rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl, Fin.snoc_castSucc]

/-- The unequal integrated-block algebra with arbitrary terminal weights.
Zero terminal weights are allowed. -/
theorem det_integrated_diffusion_block {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) :
    (Matrix.fromBlocks
      (columnDifferences (Matrix.of (fun i => Fin.snoc (U i) 1)))
      (Matrix.of (fun i j => w j * (U i j - interlacingStep n i j)))
      (columnDifferences (Matrix.of (fun i => Fin.snoc (G i) 0)))
      (Matrix.of (fun i j => w j * G i j))).det =
      (Matrix.of (fun i j => w j * G i j)).det := by
  let M := Matrix.fromBlocks
    (columnDifferences (Matrix.of (fun i => Fin.snoc (U i) 1))) (U - interlacingStep n)
    (columnDifferences (Matrix.of (fun i => Fin.snoc (G i) 0))) G
  have hmatrix : Matrix.fromBlocks
      (columnDifferences (Matrix.of (fun i => Fin.snoc (U i) 1)))
      (Matrix.of (fun i j => w j * (U i j - interlacingStep n i j)))
      (columnDifferences (Matrix.of (fun i => Fin.snoc (G i) 0)))
      (Matrix.of (fun i j => w j * G i j)) =
      Matrix.of (fun i j => Sum.elim (fun _ : Fin (n + 1) => (1 : ℝ)) w j * M i j) := by
    ext i j
    cases i <;> cases j <;> simp [M, Matrix.fromBlocks]
  rw [hmatrix, Matrix.det_mul_row, Matrix.det_mul_row]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
  rw [show M.det = G.det from det_integrated_brownian_block U G]

/-- The equal integrated-block algebra with arbitrary terminal weights. -/
theorem det_integrated_diffusion_equal_block {n : ℕ}
    (U G : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    (Matrix.fromBlocks
      ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - U) * suffixTransition n)
      (Matrix.of (fun i j => w j * (U i j - equalInterlacingStep n i j)))
      ((-G) * suffixTransition n) (Matrix.of (fun i j => w j * G i j))).det =
      (Matrix.of (fun i j => w j * G i j)).det := by
  let M := Matrix.fromBlocks
    ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - U) * suffixTransition n)
    (U - equalInterlacingStep n) ((-G) * suffixTransition n) G
  have hmatrix : Matrix.fromBlocks
      ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - U) * suffixTransition n)
      (Matrix.of (fun i j => w j * (U i j - equalInterlacingStep n i j)))
      ((-G) * suffixTransition n) (Matrix.of (fun i j => w j * G i j)) =
      Matrix.of (fun i j => Sum.elim (fun _ : Fin n => (1 : ℝ)) w j * M i j) := by
    ext i j
    cases i <;> cases j <;> simp [M, Matrix.fromBlocks]
  rw [hmatrix, Matrix.det_mul_row, Matrix.det_mul_row]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
  rw [show M.det = G.det from det_integrated_brownian_equal_block U G]

end InterlacingDiffusions
