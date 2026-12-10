module

public import InterlacingDiffusions.Analysis.BrownianIntertwining
public import InterlacingDiffusions.Kernel.BlockFormula
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import InterlacingDiffusions.Analysis.GaussianDerivative

/-! Signed Brownian block-determinant projection calculations.
No positivity or stochastic transition-law identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal

namespace InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false in
/-- Integrability when only the first block of determinant columns is integrated. -/
theorem integrable_det_fromCols_pi {m p : ℕ} (μ : Fin m → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : (Fin m ⊕ Fin p) → Fin m → ℝ → ℝ)
    (R : Matrix (Fin m ⊕ Fin p) (Fin p) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    Integrable (fun u : Fin m → ℝ =>
      (Matrix.fromCols (Matrix.of (fun i j => f i j (u j))) R).det) (Measure.pi μ) := by
  simp_rw [Matrix.det_apply', Fintype.prod_sum_type]
  simp only [Matrix.fromCols, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  apply integrable_finsetSum
  intro σ hσ
  exact ((Integrable.fintype_prod (fun j => hf (σ (Sum.inl j)) j)).mul_const _).const_mul _

set_option backward.isDefEq.respectTransparency false in
/-- Integrate one independent coordinate in each of the first block of columns. -/
theorem integral_det_fromCols_pi {m p : ℕ} (μ : Fin m → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : (Fin m ⊕ Fin p) → Fin m → ℝ → ℝ)
    (R : Matrix (Fin m ⊕ Fin p) (Fin p) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    (∫ u : Fin m → ℝ,
      (Matrix.fromCols (Matrix.of (fun i j => f i j (u j))) R).det ∂Measure.pi μ) =
      (Matrix.fromCols (Matrix.of (fun i j => ∫ a, f i j a ∂μ j)) R).det := by
  simp_rw [Matrix.det_apply', Fintype.prod_sum_type]
  simp only [Matrix.fromCols, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [integral_finsetSum _ (fun σ _ =>
    ((Integrable.fintype_prod (fun j => hf (σ (Sum.inl j)) j)).mul_const _).const_mul _)]
  simp_rw [integral_const_mul, integral_mul_const, integral_fintype_prod_eq_prod]

def columnDifferences {α : Type*} {n : ℕ} (A : Matrix α (Fin (n + 1)) ℝ) :
    Matrix α (Fin (n + 1)) ℝ :=
  Matrix.of (fun i => Fin.cons (A i 0) (fun j : Fin n => A i j.succ - A i j.castSucc))

private def differenceTransition (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  columnDifferences 1

private theorem mul_differenceTransition {α : Type*} {n : ℕ}
    (A : Matrix α (Fin (n + 1)) ℝ) : A * differenceTransition n = columnDifferences A := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, differenceTransition, columnDifferences, Matrix.one_apply]
  · simp [Matrix.mul_apply, differenceTransition, columnDifferences, Matrix.one_apply,
      mul_sub, Finset.sum_sub_distrib]

private theorem det_differenceTransition (n : ℕ) : (differenceTransition n).det = 1 := by
  have h : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det =
      (differenceTransition n).det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i
      simp [differenceTransition, columnDifferences]
    · intro i j
      simp [differenceTransition, columnDifferences]
  simpa using h.symm

/-- Taking consecutive differences of only the first block of columns leaves
the full block determinant unchanged. -/
theorem det_block_columnDifferences {n p : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (n + 1)) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin (n + 1)) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.fromBlocks (columnDifferences A) B (columnDifferences C) D).det =
      (Matrix.fromBlocks A B C D).det := by
  have hm : Matrix.fromBlocks A B C D *
      Matrix.fromBlocks (differenceTransition n) 0 0 (1 : Matrix (Fin p) (Fin p) ℝ) =
        Matrix.fromBlocks (columnDifferences A) B (columnDifferences C) D := by
    rw [Matrix.fromBlocks_multiply]
    simp [mul_differenceTransition]
  rw [← hm, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    det_differenceTransition, Matrix.det_one, one_mul, mul_one]

private def prefixSelector (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i => Fin.snoc ((1 : Matrix (Fin n) (Fin n) ℝ) i) 0)

private theorem mul_prefixSelector {α : Type*} {n : ℕ} (B : Matrix α (Fin n) ℝ) :
    B * prefixSelector n = Matrix.of (fun i => Fin.snoc (B i) 0) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, prefixSelector]
  · simp [Matrix.mul_apply, prefixSelector, Matrix.one_apply]

/-- The indicator block in the literal unequal-size formula. -/
def interlacingStep (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of (fun i j => if i.val ≤ j.val then 1 else 0)

private def upperUnit (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i j => if i ≤ j then 1 else 0)

private theorem det_upperUnit (n : ℕ) : (upperUnit n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [upperUnit]
  · intro i j hij
    change j < i at hij
    simp only [upperUnit, Matrix.of_apply, ite_eq_right (not_le.mpr hij)]

/-- The finite block-algebra calculation behind the Brownian Y projection.
The lower cumulative boundary column is zero and its nonterminal columns are
exactly the terminal D block. No determinant identity is assumed. -/
theorem det_integrated_brownian_block {n : ℕ}
    (F : Matrix (Fin (n + 1)) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks
      (columnDifferences (Matrix.of (fun i => Fin.snoc (F i) 1))) (F - interlacingStep n)
      (columnDifferences (Matrix.of (fun i => Fin.snoc (D i) 0))) D).det = D.det := by
  rw [det_block_columnDifferences]
  let M := Matrix.fromBlocks (Matrix.of (fun i => Fin.snoc (F i) 1)) (F - interlacingStep n)
    (Matrix.of (fun i => Fin.snoc (D i) 0)) D
  let E := Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0
    (-prefixSelector n) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hE : E.det = 1 := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hME : M * E = Matrix.fromBlocks (upperUnit n) (F - interlacingStep n) 0 D := by
    dsimp [M, E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, zero_add,
      ← sub_eq_add_neg, mul_prefixSelector, sub_self]
    congr 1
    · ext i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [upperUnit, Fin.le_last]
      · simp only [Matrix.sub_apply, Matrix.of_apply, Fin.snoc_castSucc, interlacingStep, upperUnit]
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
        ring
  have hdet := congrArg Matrix.det hME
  rw [Matrix.det_mul, hE, mul_one, Matrix.det_fromBlocks_zero₂₁, det_upperUnit, one_mul] at hdet
  exact hdet

private theorem inverse_interval_integral {n : ℕ} (z : Fin n → ℝ) (hz : Monotone z)
    (f G : ℝ → ℝ) (c : ℝ) (hfull : (∫ u, f u) = c)
    (hleft : ∀ a, (∫ u in Set.Iic a, f u) = G a)
    (hright : ∀ a, (∫ u in Set.Ici a, f u) = c - G a)
    (hmid : ∀ a b, a ≤ b → (∫ u in Set.Icc a b, f u) = G b - G a)
    (j : Fin (n + 1)) :
    (∫ u in inverseFibreInterval z j, f u) =
      columnDifferences (Matrix.of (fun _i : Unit => Fin.snoc (fun k => G (z k)) c)) () j := by
  cases n with
  | zero =>
    have hj : j = 0 := by apply Fin.ext; have := j.isLt; omega
    subst j
    rw [inverseFibreInterval_zero]
    simp [columnDifferences, hfull]
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 by rfl, Fin.snoc_last]
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [inverseFibreInterval_first, hleft]
      simp [columnDifferences]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [show (Fin.last n).succ = Fin.last (n + 1) by rfl,
          inverseFibreInterval_last, hright]
        simp [columnDifferences]
      · rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl,
          inverseFibreInterval_middle, hmid _ _ (hz k.castSucc_lt_succ.le)]
        simp [columnDifferences]
        rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl, Fin.snoc_castSucc]

/-- Literal Brownian specialization of the signed unequal-size block formula (12). -/
def brownianBlockDensity {n : ℕ} (v : ℝ≥0)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) : ℝ :=
  BlockFormula.unequalDensity (fun a b => gaussianPDFReal a v b) (gaussianCDF v)
    (fun a b => gaussianPDFReal a v b) (fun _ => 1) x xp y z

private def blockColumnFunction {n : ℕ} (v : ℝ≥0)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    (Fin (n + 1) ⊕ Fin n) → Fin (n + 1) → ℝ → ℝ :=
  Sum.elim (fun i _j u => gaussianPDFReal (x i) v u) (fun i _j u => gaussianC v (y i) u)

private def blockTerminalColumns {n : ℕ} (v : ℝ≥0)
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows (BlockFormula.BUnequal (gaussianCDF v) (fun _ => 1) x z)
    (BlockFormula.D (fun a b => gaussianPDFReal a v b) y z)

private theorem brownianBlockDensity_eq_partial {n : ℕ} (v : ℝ≥0)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    brownianBlockDensity v x xp y z =
      (Matrix.fromCols (Matrix.of (fun i j => blockColumnFunction v x y i j (xp j)))
        (blockTerminalColumns v x y z)).det := by
  unfold brownianBlockDensity BlockFormula.unequalDensity
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromCols, Matrix.fromRows, blockColumnFunction, blockTerminalColumns,
      BlockFormula.A, BlockFormula.C, gaussianC] <;> rfl

/-- Actual integrability over the inverse interlacing fibre of the signed block density. -/
theorem integrableOn_brownianBlockDensity {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IntegrableOn (fun xp => brownianBlockDensity v x xp y z) (inverseFibre z) volume := by
  simp_rw [brownianBlockDensity_eq_partial]
  unfold IntegrableOn
  rw [inverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  apply integrable_det_fromCols_pi
  intro i j
  cases i with
  | inl i => exact (integrable_gaussianPDFReal (x i) v).restrict
  | inr i => exact (integrable_gaussianC hv (y i)).restrict

/-- The actual signed Brownian block determinant projects onto the Gaussian
Karlin--McGregor determinant after integrating the terminal upper level.
This is the analytic density identity behind Proposition 2.10, not a claim
that the signed block formula is a transition law. -/
theorem integral_brownianBlockDensity {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hz : StrictMono z) :
    (∫ xp : Fin (n + 1) → ℝ in inverseFibre z, brownianBlockDensity v x xp y z) =
      determinantKernel (fun a b => gaussianPDFReal a v b) y z := by
  simp_rw [brownianBlockDensity_eq_partial]
  rw [inverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  have hf (i : Fin (n + 1) ⊕ Fin n) (j : Fin (n + 1)) :
      Integrable (blockColumnFunction v x y i j)
        (volume.restrict (inverseFibreInterval z j)) := by
    cases i with
    | inl i => exact (integrable_gaussianPDFReal (x i) v).restrict
    | inr i => exact (integrable_gaussianC hv (y i)).restrict
  rw [integral_det_fromCols_pi
    (fun j : Fin (n + 1) => volume.restrict (inverseFibreInterval z j))
    (blockColumnFunction v x y) (blockTerminalColumns v x y z) hf]
  let F : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of (fun i j => gaussianCDF v (x i) (z j))
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => gaussianPDFReal (y i) v (z j))
  have hleft : Matrix.of (fun i j => ∫ u in inverseFibreInterval z j,
      blockColumnFunction v x y i j u) =
      Matrix.fromRows (columnDifferences (Matrix.of (fun i => Fin.snoc (F i) 1)))
        (columnDifferences (Matrix.of (fun i => Fin.snoc (D i) 0))) := by
    ext i j
    cases i with
    | inl i =>
      have h := inverse_interval_integral z hz.monotone (gaussianPDFReal (x i) v)
        (gaussianCDF v (x i)) 1 (integral_gaussianPDFReal_eq_one (x i) hv)
        (integral_gaussianPDFReal_Iic v (x i))
        (integral_gaussianPDFReal_right_tail hv (x i))
        (fun a b hab => integral_gaussianPDFReal_Icc_fixed (x i) hab) j
      exact h
    | inr i =>
      have h := inverse_interval_integral z hz.monotone (gaussianC v (y i))
        (gaussianPDFReal (y i) v) 0 (integral_gaussianC hv (y i))
        (integral_gaussianC_Iic hv (y i))
        (fun a => by simpa using integral_gaussianC_Ici hv (y i) a)
        (fun a b hab => integral_gaussianC_Icc hv (y i) hab) j
      exact h
  have hright : blockTerminalColumns v x y z = Matrix.fromRows (F - interlacingStep n) D := by
    ext i j
    cases i with
    | inl i =>
      change (1 : ℝ) * (gaussianCDF v (x i) (z j) - (if i.val ≤ j.val then 1 else 0)) =
        gaussianCDF v (x i) (z j) - (if i.val ≤ j.val then 1 else 0)
      ring
    | inr i => rfl
  rw [hleft, hright, Matrix.fromCols_fromRows_eq_fromBlocks]
  exact det_integrated_brownian_block F D

end InterlacingDiffusions
