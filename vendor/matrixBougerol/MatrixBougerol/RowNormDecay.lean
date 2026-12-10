module

public import MatrixBougerol.RowNormDecayComparison
public import MatrixBougerol.MultiplicativeRowEnergyAlgebra
public import MatrixBougerol.Equation6CoordinateLipschitz

/-! Deterministic bridge from actual finite row-energy logarithmic rates to
the matrix operator-norm rate and an eventual exponential decay envelope.
All norm comparisons are proved using the checked finite-dimensional maps. -/

@[expose] public section

open Set Filter Matrix
open scoped NNReal Topology BigOperators Matrix.Norms.L2Operator
open MatrixBougerol.MultiplicativeRowEnergy MatrixBougerol.HermitianFunctionalLipschitz
open MatrixBougerol.Equation6CoordinateLipschitz MatrixBougerol.RowNormDecayFiniteSum
open MatrixBougerol.RowNormDecayComparison

namespace MatrixBougerol.RowNormDecay

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma total_rowEnergy_eq_matrixEnergy (A : Matrix n n ℂ) :
    (∑ i, rowEnergy A i) = matrixEnergy A := by
  simp only [rowEnergy_eq_sum_normSq, Complex.normSq_eq_norm_sq, matrixEnergy]

/-- The existing actual Euclidean coordinate maps compare Frobenius energy
and the source operator norm, with explicit positive finite constants. -/
lemma matrixEnergy_opNorm_comparison (A : Matrix n n ℂ) :
    matrixEnergy A ≤ (max 1 ‖(euclideanCoordinates (n := n))‖) ^ 2 * ‖A‖ ^ 2 ∧
    ‖A‖ ^ 2 ≤ (max 1 ‖(fromEuclidean (n := n))‖) ^ 2 * matrixEnergy A := by
  have h1 : ‖euclideanCoordinates A‖ ≤ max 1 ‖(euclideanCoordinates (n := n))‖ * ‖A‖ :=
    ((euclideanCoordinates (n := n)).le_opNorm A).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg A))
  have h2 : ‖A‖ ≤ max 1 ‖(fromEuclidean (n := n))‖ * ‖euclideanCoordinates A‖ := by
    calc
      _ = ‖fromEuclidean (euclideanCoordinates A)‖ := by rw [fromEuclidean_coordinates]
      _ ≤ ‖(fromEuclidean (n := n))‖ * ‖euclideanCoordinates A‖ :=
        (fromEuclidean (n := n)).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  constructor
  · have h := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa only [mul_pow, euclideanCoordinates_norm_sq] using h
  · have h := pow_le_pow_left₀ (norm_nonneg _) h2 2
    simpa only [mul_pow, euclideanCoordinates_norm_sq] using h

/-- Common exact row-energy logarithmic rates give half that rate for the
actual matrix operator norm. No eigenvalue map or eigenvalue SDE is required. -/
theorem operatorNorm_log_rate_of_rowEnergy [Nonempty n]
    (M : ℝ≥0 → Matrix n n ℂ) (L : ℝ)
    (hpos : ∀ i t, 0 < rowEnergy (M t) i)
    (hlim : ∀ i, Tendsto (fun t : ℝ≥0 => Real.log (rowEnergy (M t) i) / (t : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 => Real.log ‖M t‖ / (t : ℝ)) atTop (𝓝 (L/2)) := by
  have hE : Tendsto (fun t : ℝ≥0 => Real.log (matrixEnergy (M t)) / (t : ℝ)) atTop (𝓝 L) := by
    simpa only [total_rowEnergy_eq_matrixEnergy] using
      finite_positive_sum_log_rate (fun i t => rowEnergy (M t) i) L hpos hlim
  have hEp (t) : 0 < matrixEnergy (M t) := by
    rw [← total_rowEnergy_eq_matrixEnergy]
    exact Finset.sum_pos (fun i _ => hpos i t) Finset.univ_nonempty
  have hMp (t) : 0 < ‖M t‖ := by
    by_contra h
    have hz : ‖M t‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hh := (matrixEnergy_opNorm_comparison (M t)).1
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact (not_le_of_gt (hEp t)) hh
  exact square_comparable_log_rate (fun t => ‖M t‖) (fun t => matrixEnergy (M t))
    ((max 1 ‖(euclideanCoordinates (n := n))‖) ^ 2)
    ((max 1 ‖(fromEuclidean (n := n))‖) ^ 2) L
    (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hMp hEp
    (fun t => (matrixEnergy_opNorm_comparison (M t)).1)
    (fun t => (matrixEnergy_opNorm_comparison (M t)).2) hE

/-- A negative common row rate supplies a genuine eventual exponential
operator-norm envelope, with a produced strictly positive decay constant. -/
theorem exponential_decay_of_rowEnergy [Nonempty n]
    (M : ℝ≥0 → Matrix n n ℂ) (L : ℝ)
    (hpos : ∀ i t, 0 < rowEnergy (M t) i)
    (hlim : ∀ i, Tendsto (fun t : ℝ≥0 => Real.log (rowEnergy (M t) i) / (t : ℝ)) atTop (𝓝 L))
    (hL : L < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop, ‖M t‖ ≤ Real.exp (-c * (t : ℝ)) :=
  exists_eventual_exponential_decay (fun t => ‖M t‖) (L/2)
    (operatorNorm_log_rate_of_rowEnergy M L hpos hlim) (by linarith)

end MatrixBougerol.RowNormDecay
