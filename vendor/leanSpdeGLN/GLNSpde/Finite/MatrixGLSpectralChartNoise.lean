module

public import GLNSpde.Finite.MatrixGLSpectralChartCovariance

/-! The literal normalized spectral-noise rows of the actual left Gram
matrix. Their orthonormality is proved from the genuine gradients and the
checked matrix covariance, ready for Brownian stochastic rotation. -/

@[expose] public section

open Matrix
open scoped BigOperators Topology
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The exact unscaled spectral noise is `2*x_i` times this row, so after
the source time change by one quarter its coefficient is `x_i`. -/
noncomputable def spectralChartNoiseCoefficient {n : ℕ} (M : ComplexMatrix n)
    (i : Fin n) (a : MatrixDriver n) : ℝ :=
  fderiv ℝ (spectralChartEigenvalue i) (coordinatesOfMatrix (glLeftGram M))
    (coordinatesOfMatrix (glLeftGramDiffusion a M)) / (2*(glMatrix_sortedGram M).1 i)

/-- The normalized actual spectral rows are orthonormal whenever the
actual Gram spectrum is simple and strictly positive. -/
theorem spectralChartNoiseCoefficient_rowGram {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1)
    (hp : ∀ k, 0 < (glMatrix_sortedGram M).1 k) (i j : Fin n) :
    (∑ a, spectralChartNoiseCoefficient M i a * spectralChartNoiseCoefficient M j a) =
      if i = j then 1 else 0 := by
  let x := (glMatrix_sortedGram M).1
  let R (k : Fin n) (a : MatrixDriver n) :=
    fderiv ℝ (spectralChartEigenvalue k) (coordinatesOfMatrix (glLeftGram M))
      (coordinatesOfMatrix (glLeftGramDiffusion a M))
  have hc := spectralChart_cutoff_edge_covariance M hs i j
    (spectralChartEigenvalue i) (spectralChartEigenvalue j)
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  have he : (∑ a, spectralChartNoiseCoefficient M i a * spectralChartNoiseCoefficient M j a) =
      (∑ a, R i a * R j a) / (4*x i*x j) := by
    simp only [spectralChartNoiseCoefficient, div_mul_div_comm, ← Finset.sum_div]
    congr 1
    dsimp only [x]
    ring
  rw [he]
  change (1/4:ℝ)*(∑ a, R i a * R j a) = if i=j then (x i)^2 else 0 at hc
  have hi : x i ≠ 0 := (hp i).ne'
  have hj : x j ≠ 0 := (hp j).ne'
  by_cases hij : i = j
  · subst j
    simp only [ite_true] at hc ⊢
    have hh : (∑ a, R i a * R i a) = 4*(x i)^2 := by linarith
    rw [hh]
    field_simp
    <;> ring
  · simp only [hij, ite_false] at hc ⊢
    have hh : (∑ a, R i a * R j a) = 0 := by linarith
    simp [hh]

/-- Individual normalized actual coefficients are bounded by one, as a
proved consequence of their exact diagonal row Gram identity. -/
theorem spectralChartNoiseCoefficient_bound {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1)
    (hp : ∀ k, 0 < (glMatrix_sortedGram M).1 k) (i : Fin n) (a : MatrixDriver n) :
    |spectralChartNoiseCoefficient M i a| ≤ 1 := by
  have hh := spectralChartNoiseCoefficient_rowGram M hs hp i i
  simp only [ite_true, ← pow_two] at hh
  have hsquare : (spectralChartNoiseCoefficient M i a)^2 ≤ 1 := by
    rw [← hh]
    exact Finset.single_le_sum (fun b _ => sq_nonneg (spectralChartNoiseCoefficient M i b))
      (Finset.mem_univ a)
  nlinarith [sq_abs (spectralChartNoiseCoefficient M i a), abs_nonneg (spectralChartNoiseCoefficient M i a)]

/-- Every finite real projection of the normalized actual coefficient rows
has exactly the Euclidean energy required by the checked Brownian
characterization machinery. -/
theorem spectralChartNoiseCoefficient_projection_energy {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1)
    (hp : ∀ k, 0 < (glMatrix_sortedGram M).1 k) (η : Fin n → ℝ) :
    (∑ a : MatrixDriver n, (∑ i, η i * spectralChartNoiseCoefficient M i a)^2) = ∑ i, (η i)^2 := by
  classical
  calc
    _ = ∑ a : MatrixDriver n, ∑ i, ∑ j, η i * η j *
        (spectralChartNoiseCoefficient M i a * spectralChartNoiseCoefficient M j a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, η i * η j * (∑ a,
        spectralChartNoiseCoefficient M i a * spectralChartNoiseCoefficient M j a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [spectralChartNoiseCoefficient_rowGram M hs hp]
      simp [mul_ite, pow_two]

end GLNSpde
