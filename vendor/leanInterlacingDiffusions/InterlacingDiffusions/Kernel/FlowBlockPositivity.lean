module

public import InterlacingDiffusions.Kernel.FlowRectangularDensity
public import InterlacingDiffusions.Analysis.DiffusionBlockBoundary
import Mathlib.Tactic

/-! The source block kernels inherit the rectangle sign after the actual
positive speed scaling. Coalescing corner laws remain the stochastic input. -/

@[expose] public section
noncomputable section

open Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions

/-- The positions in the alternating source order of the unequal pair. -/
def unequalFlowRank {n : ℕ} : Fin (n + 1) ⊕ Fin n → ℕ
  | .inl i => 2 * i.val
  | .inr j => 2 * j.val + 1

/-- The positions in the alternating source order of the equal pair. -/
def equalFlowRank {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | .inl i => 2 * i.val + 1
  | .inr j => 2 * j.val

/-- The subtracted indicator in the coalescing CDF, regrouped by level. -/
def flowRankShift {K : Type*} (rank : K → ℕ) : Matrix K K ℝ :=
  fun i j => if rank i < rank j then 1 else 0

@[simp] theorem unequalFlowRankShift_upperRight {n : ℕ}
    (i : Fin (n + 1)) (j : Fin n) :
    flowRankShift unequalFlowRank (.inl i) (.inr j) = (if i.val ≤ j.val then 1 else 0) := by
  have h : 2 * i.val < 2 * j.val + 1 ↔ i.val ≤ j.val := by omega
  simp only [flowRankShift, unequalFlowRank, h]

@[simp] theorem equalFlowRankShift_upperRight {n : ℕ} (i j : Fin n) :
    flowRankShift equalFlowRank (.inl i) (.inr j) = (if i.val < j.val then 1 else 0) := by
  have h : 2 * i.val + 1 < 2 * j.val ↔ i.val < j.val := by omega
  simp only [flowRankShift, equalFlowRank, h]

/-- The positive speed scaling of the actual mixed derivative is the literal
block matrix once the D entry is identified by differentiated duality. -/
theorem speed_scaled_flowCDFMixedDerivative_eq_diffusionBlockMatrix {nx ny : ℕ}
    (shift : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hD : ∀ i j, BlockFormula.DCDF F mhat (y i) (yp j) = phat (y i) (yp j)) :
    diagonal (Sum.elim (fun _ : Fin nx => (1 : ℝ)) (fun i => (mhat (y i))⁻¹)) *
        flowCDFMixedDerivativeMatrix shift p F x xp y yp *
      diagonal (Sum.elim (fun _ : Fin nx => 1) (fun j => mhat (yp j))) =
      diffusionBlockMatrix (fun i j => shift (.inl i) (.inr j)) p F phat mhat x xp y yp := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j
  · change 1 * p (x i) (xp j) * 1 = p (x i) (xp j)
    ring
  · change 1 * (F (x i) (yp j) - shift (.inl i) (.inr j)) * mhat (yp j) = _
    change 1 * (F (x i) (yp j) - shift (.inl i) (.inr j)) * mhat (yp j) =
      mhat (yp j) * (F (x i) (yp j) - shift (.inl i) (.inr j))
    ring
  · change (mhat (y i))⁻¹ * (-deriv (fun z => p z (xp j)) (y i)) * 1 =
      -(mhat (y i))⁻¹ * deriv (fun z => p z (xp j)) (y i)
    ring
  · change (mhat (y i))⁻¹ * (-deriv (fun z => F z (yp j)) (y i)) * mhat (yp j) =
      phat (y i) (yp j)
    rw [← hD i j, BlockFormula.DCDF, div_eq_mul_inv]
    ring

/-- Nonnegative mixed rectangular differences imply nonnegativity of the
literal speed-weighted block density. The finite rectangle premise can be
discharged by the actual joint-flow corner law. -/
theorem diffusionBlockDensity_nonneg_of_mixed_rectangles {nx ny : ℕ}
    (shift : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hMy : ∀ i, 0 < mhat (y i)) (hMyp : ∀ i, 0 < mhat (yp i))
    (hD : ∀ i j, BlockFormula.DCDF F mhat (y i) (yp j) = phat (y i) (yp j))
    (hX : ∀ i j, HasDerivAt (F (x i)) (p (x i) (xp j)) (xp j))
    (hY : ∀ i j, HasDerivAt (F (y i)) (p (y i) (xp j)) (xp j))
    (hYnear : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i j,
      HasDerivAt (F (y i + k)) (p (y i + k) (xp j)) (xp j))
    (hP : ∀ i j, DifferentiableAt ℝ (fun z => p z (xp j)) (y i))
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z (yp j)) (y i))
    (hRect : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 ≤ (flowCDFRectangleMatrix shift F x xp (fun j => xp j + h)
        y (fun i => y i + k) yp).det) :
    0 ≤ diffusionBlockDensity (fun i j => shift (.inl i) (.inr j)) p F phat mhat x xp y yp := by
  have h := flowCDFMixedDerivative_det_nonneg shift p F x xp yp y hX hY hYnear hP hF hRect
  change 0 ≤ (diffusionBlockMatrix (fun i j => shift (.inl i) (.inr j)) p F phat mhat x xp y yp).det
  rw [← speed_scaled_flowCDFMixedDerivative_eq_diffusionBlockMatrix
    shift p F phat mhat x xp y yp hD, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg ?_) h) (Finset.prod_nonneg ?_)
  · intro i _
    rcases i with i | i
    · exact zero_le_one
    · exact inv_nonneg.mpr (hMy i).le
  · intro i _
    rcases i with i | i
    · exact zero_le_one
    · exact (hMyp i).le

end InterlacingDiffusions
