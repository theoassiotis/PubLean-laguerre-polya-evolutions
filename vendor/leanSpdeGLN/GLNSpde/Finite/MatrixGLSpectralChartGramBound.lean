module

public import GLNSpde.Finite.MatrixGLSpectralChartStratumSDE
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Control the ambient Gram-coordinate radius in the compact-exit sensor
by the actual ordered particle coordinates. This closes the norm adapter
needed when comparing compact matrix exits with a global strict particle
path. The bound includes tied and singular matrices. -/

@[expose] public section

open Matrix
open scoped Topology
open scoped BigOperators
open Matrix
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Every entry of a matrix with a displayed unitary real diagonalization
is bounded by the sum of absolute spectral coordinates. -/
theorem spectralChart_entry_norm_le_spectral_abs_sum {n : ℕ} (A U : ComplexMatrix n)
    (hU : Uᴴ*U=1 ∧ U*Uᴴ=1) (x : Fin n → ℝ)
    (hd : U*A*Uᴴ = Matrix.diagonal fun k => (x k : ℂ)) (i j : Fin n) :
    ‖A i j‖ ≤ ∑ k, |x k| := by
  have hmem : U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr hU.2
  have hbound (a b : Fin n) : ‖U a b‖ ≤ 1 := entry_norm_bound_of_unitary hmem a b
  have hA : A = Uᴴ*(Matrix.diagonal fun k => (x k : ℂ))*U := by
    rw [← hd]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU.1, Matrix.one_mul]
    rw [Matrix.mul_one]
  have he : A i j = ∑ k, star (U k i) * (x k : ℂ) * U k j := by
    rw [hA,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  have hl := mul_le_mul_of_nonneg_right (hbound k i) (abs_nonneg (x k))
  simpa only [one_mul,mul_one] using
    mul_le_mul hl (hbound k j) (norm_nonneg (U k j)) (mul_nonneg zero_le_one (abs_nonneg (x k)))

/-- The receiving full real coordinate norm is bounded by the same finite
spectral absolute sum. -/
theorem spectralChart_coordinate_norm_le_spectral_abs_sum {n : ℕ} (A U : ComplexMatrix n)
    (hU : Uᴴ*U=1 ∧ U*Uᴴ=1) (x : Fin n → ℝ)
    (hd : U*A*Uᴴ = Matrix.diagonal fun k => (x k : ℂ)) :
    ‖coordinatesOfMatrix A‖ ≤ ∑ k, |x k| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  rintro ⟨i,j,b⟩
  have hh := spectralChart_entry_norm_le_spectral_abs_sum A U hU x hd i j
  cases b
  · exact (Complex.abs_re_le_norm (A i j)).trans hh
  · exact (Complex.abs_im_le_norm (A i j)).trans hh

/-- The ambient left-Gram coordinate norm in the actual compact sensor is
controlled by the sum of the actual nonnegative ordered squared singular
values. No simple-spectrum or invertibility premise is required. -/
theorem spectralChartGramCoordinate_norm_le_spectralSum {n : ℕ} (M : ComplexMatrix n) :
    ‖coordinatesOfMatrix (glLeftGram M)‖ ≤ ∑ k, (glMatrix_sortedGram M).1 k := by
  obtain ⟨U,hU,hd⟩ := exists_spectralChart_ordered_frame (glLeftGram M) (glLeftGram_isHermitian M)
  have hh := spectralChart_coordinate_norm_le_spectral_abs_sum (glLeftGram M) U hU
    (glMatrix_sortedGram M).1 hd
  apply hh.trans_eq
  exact Finset.sum_congr rfl fun k _ => abs_of_nonneg ((glMatrix_sortedGram M).2.2 k)

/-- Unitary diagonalization identifies the real matrix trace with the sum
of the displayed actual spectral coordinates. -/
theorem spectralChart_trace_re_eq_spectral_sum {n : ℕ} (A U : ComplexMatrix n)
    (hU : Uᴴ*U=1 ∧ U*Uᴴ=1) (x : Fin n → ℝ)
    (hd : U*A*Uᴴ = Matrix.diagonal fun k => (x k : ℂ)) :
    (Matrix.trace A).re = ∑ k, x k := by
  have hh := congrArg (fun B : ComplexMatrix n => (Matrix.trace B).re) hd
  rw [Matrix.trace_mul_cycle,hU.1,Matrix.one_mul] at hh
  simpa only [Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re] using hh

/-- The spectral sum is at most rank times the ambient Gram-coordinate
norm. Together with the reverse bound, this sandwiches compact cutoffs
using only particle-coordinate bounds. -/
theorem spectralChart_spectralSum_le_rank_mul_GramCoordinate_norm {n : ℕ} (M : ComplexMatrix n) :
    (∑ k, (glMatrix_sortedGram M).1 k) ≤ (n:ℝ)*‖coordinatesOfMatrix (glLeftGram M)‖ := by
  obtain ⟨U,hU,hd⟩ := exists_spectralChart_ordered_frame (glLeftGram M) (glLeftGram_isHermitian M)
  rw [← spectralChart_trace_re_eq_spectral_sum (glLeftGram M) U hU (glMatrix_sortedGram M).1 hd]
  have hb (i : Fin n) : (glLeftGram M i i).re ≤ ‖coordinatesOfMatrix (glLeftGram M)‖ := by
    have hh := norm_le_pi_norm (coordinatesOfMatrix (glLeftGram M)) (i,i,false)
    exact (le_abs_self _).trans hh
  calc
    _ = ∑ i, (glLeftGram M i i).re := by simp only [Matrix.trace,Complex.re_sum,Matrix.diag_apply]
    _ ≤ ∑ i : Fin n, ‖coordinatesOfMatrix (glLeftGram M)‖ := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp

/-- Purely particle-coordinate bounds imply membership in the compact
Gram-coordinate stratum. This controls the ambient radius component of
the actual stopping clock during comparison with a strict particle path. -/
theorem spectralChartGram_mem_stratum_of_spectral_bounds {n m : ℕ} (M : ComplexMatrix n)
    (hsum : (∑ i, (glMatrix_sortedGram M).1 i) ≤ (m:ℝ)+1)
    (hpos : ∀ i, spectralChartFloor m ≤ (glMatrix_sortedGram M).1 i)
    (hgap : ∀ i j, i ≠ j → spectralChartFloor m ≤
      |(glMatrix_sortedGram M).1 i-(glMatrix_sortedGram M).1 j|) :
    coordinatesOfMatrix (glLeftGram M) ∈ spectralChartCompactStratum n m := by
  apply (spectralChartStratumSensor_nonneg_iff _).mpr
  refine ⟨(spectralChartGramCoordinate_norm_le_spectralSum M).trans hsum,?_,?_⟩
  · intro i
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hpos i
  · intro i j hij
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hgap i j hij

end GLNSpde
