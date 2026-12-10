module

public import InterlacingDiffusions.Kernel.CoalescingRectangularDeterminant
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! Passage from actual rectangular differences to the mixed density by
two genuine one-sided derivative limits, in the source differentiation order. -/

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions

/-- The grouped matrix after terminal-X differentiation, with the finite
starting-Y rectangle differences still present. -/
def flowCDFColumnDerivativeMatrix {ι κ : Type*}
    (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (p F : ℝ → ℝ → ℝ)
    (x xp : ι → ℝ) (lY uY yp : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun
  | .inl i, .inl j => p (x i) (xp j)
  | .inl i, .inr j => F (x i) (yp j) - shift (.inl i) (.inr j)
  | .inr i, .inl j => p (lY i) (xp j) - p (uY i) (xp j)
  | .inr i, .inr j => F (lY i) (yp j) - F (uY i) (yp j)

/-- The literal unweighted mixed derivative matrix, with the starting-Y
sign incorporated in each lower row. -/
def flowCDFMixedDerivativeMatrix {ι κ : Type*}
    (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (p F : ℝ → ℝ → ℝ)
    (x xp : ι → ℝ) (y yp : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun
  | .inl i, .inl j => p (x i) (xp j)
  | .inl i, .inr j => F (x i) (yp j) - shift (.inl i) (.inr j)
  | .inr i, .inl j => -deriv (fun z => p z (xp j)) (y i)
  | .inr i, .inr j => -deriv (fun z => F z (yp j)) (y i)

section Limits

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (p F : ℝ → ℝ → ℝ)
variable (x xp : ι → ℝ) (yp : κ → ℝ)

private theorem tendsto_flowCDFColumnDerivative_det (lY uY : κ → ℝ)
    (hX : ∀ i j, HasDerivAt (F (x i)) (p (x i) (xp j)) (xp j))
    (hL : ∀ i j, HasDerivAt (F (lY i)) (p (lY i) (xp j)) (xp j))
    (hU : ∀ i j, HasDerivAt (F (uY i)) (p (uY i) (xp j)) (xp j)) :
    Tendsto (fun h : ℝ => ((flowCDFRectangleMatrix shift F x xp (fun j => xp j + h)
      lY uY yp) * diagonal (Sum.elim (fun _ : ι => h⁻¹) (fun _ : κ => 1))).det)
      (𝓝[>] 0) (𝓝 (flowCDFColumnDerivativeMatrix shift p F x xp lY uY yp).det) := by
  have hc : Continuous (fun A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ => A.det) := continuous_id.matrix_det
  apply hc.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [Matrix.mul_diagonal, flowCDFRectangleMatrix, flowCDFColumnDifferences, Sum.elim_inl,
      flowCDFColumnDerivativeMatrix, smul_eq_mul, mul_comm] using
      (hX i j).tendsto_slope_zero_right
  · simpa only [Matrix.mul_diagonal, flowCDFRectangleMatrix, flowCDFColumnDifferences, Sum.elim_inl,
      Sum.elim_inr, mul_one, flowCDFColumnDerivativeMatrix] using
      (tendsto_const_nhds (x := F (x i) (yp j) - shift (.inl i) (.inr j)))
  · simpa only [Matrix.mul_diagonal, flowCDFRectangleMatrix, flowCDFColumnDifferences, Sum.elim_inl,
      Sum.elim_inr, flowCDFColumnDerivativeMatrix, smul_eq_mul, sub_mul,
      mul_comm] using ((hL i j).tendsto_slope_zero_right.sub (hU i j).tendsto_slope_zero_right)
  · simp only [Matrix.mul_diagonal, flowCDFRectangleMatrix, flowCDFColumnDifferences, Sum.elim_inr,
      mul_one, flowCDFColumnDerivativeMatrix]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun _ => by ring)

private theorem tendsto_flowCDFMixedDerivative_det (y : κ → ℝ)
    (hP : ∀ i j, DifferentiableAt ℝ (fun z => p z (xp j)) (y i))
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z (yp j)) (y i)) :
    Tendsto (fun k : ℝ => (diagonal (Sum.elim (fun _ : ι => 1) (fun _ : κ => k⁻¹)) *
      flowCDFColumnDerivativeMatrix shift p F x xp y (fun i => y i + k) yp).det)
      (𝓝[>] 0) (𝓝 (flowCDFMixedDerivativeMatrix shift p F x xp y yp).det) := by
  have hc : Continuous (fun A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ => A.det) := continuous_id.matrix_det
  apply hc.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [Matrix.diagonal_mul, Sum.elim_inl, one_mul, flowCDFColumnDerivativeMatrix,
      flowCDFMixedDerivativeMatrix] using (tendsto_const_nhds (x := p (x i) (xp j)))
  · simpa only [Matrix.diagonal_mul, Sum.elim_inl, one_mul, flowCDFColumnDerivativeMatrix,
      flowCDFMixedDerivativeMatrix] using
      (tendsto_const_nhds (x := F (x i) (yp j) - shift (.inl i) (.inr j)))
  · simpa only [Matrix.diagonal_mul, Sum.elim_inr, flowCDFColumnDerivativeMatrix,
      flowCDFMixedDerivativeMatrix, smul_eq_mul, Pi.neg_apply, neg_sub_neg] using
      (hP i j).hasDerivAt.neg.tendsto_slope_zero_right
  · simpa only [Matrix.diagonal_mul, Sum.elim_inr, flowCDFColumnDerivativeMatrix,
      flowCDFMixedDerivativeMatrix, smul_eq_mul, Pi.neg_apply, neg_sub_neg] using
      (hF i j).hasDerivAt.neg.tendsto_slope_zero_right

private theorem det_diagonal_nonneg_of_entries {K : Type*} [Fintype K] [DecidableEq K]
    (w : K → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ (diagonal w).det := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_nonneg (fun i _ => hw i)

/-- Nonnegativity passes from the actual rectangle increments to the
mixed derivative, by taking terminal-X limits first and starting-Y
limits second. No sign inference from separate monotonicity is used. -/
theorem flowCDFMixedDerivative_det_nonneg (y : κ → ℝ)
    (hX : ∀ i j, HasDerivAt (F (x i)) (p (x i) (xp j)) (xp j))
    (hY : ∀ i j, HasDerivAt (F (y i)) (p (y i) (xp j)) (xp j))
    (hYnear : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ i j,
      HasDerivAt (F (y i + k)) (p (y i + k) (xp j)) (xp j))
    (hP : ∀ i j, DifferentiableAt ℝ (fun z => p z (xp j)) (y i))
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z (yp j)) (y i))
    (hRect : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 ≤ (flowCDFRectangleMatrix shift F x xp (fun j => xp j + h)
        y (fun i => y i + k) yp).det) :
    0 ≤ (flowCDFMixedDerivativeMatrix shift p F x xp y yp).det := by
  have hkPos : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  have hCol : ∀ᶠ k : ℝ in 𝓝[>] 0,
      0 ≤ (flowCDFColumnDerivativeMatrix shift p F x xp y (fun i => y i + k) yp).det := by
    filter_upwards [hYnear, hRect] with k hk hR
    apply ge_of_tendsto (tendsto_flowCDFColumnDerivative_det shift p F x xp yp
      y (fun i => y i + k) hX hY hk)
    filter_upwards [hkPos, hR] with h hh hn
    rw [Matrix.det_mul]
    refine mul_nonneg hn (det_diagonal_nonneg_of_entries _ ?_)
    intro i
    cases i <;> simp [hh.le]
  apply ge_of_tendsto (tendsto_flowCDFMixedDerivative_det shift p F x xp yp y hP hF)
  filter_upwards [hkPos, hCol] with k hk hn
  rw [Matrix.det_mul]
  refine mul_nonneg (det_diagonal_nonneg_of_entries _ ?_) hn
  intro i
  cases i <;> simp [hk.le]

end Limits

end InterlacingDiffusions
