module

public import GLNSpde.Finite.MatrixGLSpectralChartGradient

/-! A concrete smooth local eigenvector chart for the actual simple ordered
Hermitian spectral coordinate. The adjugate construction fixes its i-th
component to one. It is used only near a simple diagonal matrix. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual complex characteristic determinant vanishes at each ordered
spectral coordinate; this retains both real and imaginary components. -/
theorem spectralChartCharacteristic_det_eigenvalue {n : ℕ}
    (z : MatrixDriver n → ℝ) (i : Fin n) :
    (Matrix.diagonal (fun _ : Fin n => (spectralChartEigenvalue i z : ℂ)) -
      spectralChartProjection z).det = 0 := by
  have hh := OV.MatrixModel.charpoly_eval_eigenvalues (spectralChartHermitian z)
    (spectralChartEigenvalue i z)
  have hr : (OV.Orbital.rootPolynomial (OV.MatrixModel.eigenvalues (spectralChartHermitian z))).eval
      (spectralChartEigenvalue i z) = 0 := by
    simp only [OV.Orbital.rootPolynomial, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hr] at hh
  simpa [Matrix.eval_charpoly, spectralChartHermitian, Matrix.smul_one_eq_diagonal] using hh

/-- Adjugate column of the characteristic matrix at its actual root. -/
noncomputable def spectralChartAdjugateColumn {n : ℕ} (i j : Fin n)
    (z : MatrixDriver n → ℝ) : ℂ :=
  (Matrix.diagonal (fun _ : Fin n => (spectralChartEigenvalue i z : ℂ)) -
    spectralChartProjection z).adjugate j i

/-- Normalize by the diagonal cofactor. This chart is used where that
cofactor is nonzero; its global definition makes no nonvanishing claim. -/
noncomputable def spectralChartEigenvector {n : ℕ} (i j : Fin n)
    (z : MatrixDriver n → ℝ) : ℂ :=
  spectralChartAdjugateColumn i j z / spectralChartAdjugateColumn i i z

/-- Cofactors are smooth wherever the actual selected eigenvalue is smooth. -/
theorem contDiffAt_spectralChartAdjugateColumn {n : ℕ} (i j : Fin n)
    (z : MatrixDriver n → ℝ)
    (hs : Function.Injective (fun k => spectralChartEigenvalue k z)) :
    ContDiffAt ℝ ∞ (spectralChartAdjugateColumn i j) z := by
  unfold spectralChartAdjugateColumn
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.const_smul
  apply contDiffAt_prod
  intro k _
  by_cases hki : σ k = i
  · simp only [Matrix.updateRow_apply, hki, if_true]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply, hki, if_false, Matrix.sub_apply]
    apply ContDiffAt.sub
    · by_cases hsk : σ k = k
      · simp only [Matrix.diagonal_apply_eq, hsk]
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (contDiffAt_spectralChartEigenvalue_of_simple z i hs)
      · simp only [Matrix.diagonal_apply_ne _ hsk]
        exact contDiffAt_const
    · exact (contDiff_spectralChartProjection_entry (σ k) k).contDiffAt

/-- At a decreasing real diagonal, the chosen cofactor is precisely the
product of the spectral gaps. -/
theorem spectralChartAdjugateColumn_real_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (i j : Fin n) :
    spectralChartAdjugateColumn i j
      (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ))) =
      if j = i then ((∏ k ∈ Finset.univ.erase i, (x i - x k)) : ℝ) else 0 := by
  classical
  have hd : Matrix.diagonal (fun _ : Fin n => (x i : ℂ)) -
      Matrix.diagonal (fun k => (x k : ℂ)) =
      Matrix.diagonal (fun k => ((x i-x k : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  simp only [spectralChartAdjugateColumn, spectralChartEigenvalue_real_diagonal x hx,
    spectralChartProjection_coordinates (Matrix.diagonal (fun k => (x k : ℂ)))
      (by simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]),
    hd, Matrix.adjugate_diagonal]
  by_cases hji : j = i
  · subst j
    simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_sub, ← Complex.ofReal_prod, if_true]
  · simp [Matrix.diagonal_apply_ne _ hji, hji]

/-- The concrete normalized chart is smooth near each simple real diagonal. -/
theorem contDiffAt_spectralChartEigenvector_real_diagonal {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (i j : Fin n) :
    ContDiffAt ℝ ∞ (spectralChartEigenvector i j)
      (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ))) := by
  have hsimple : Function.Injective (fun k => spectralChartEigenvalue k
      (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ)))) := by
    simpa only [spectralChartEigenvalue_real_diagonal x hx] using hs
  have hn : spectralChartAdjugateColumn i i
      (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ))) ≠ 0 := by
    simpa only [spectralChartAdjugateColumn_real_diagonal x hx, if_true,
      Complex.ofReal_ne_zero] using rootProduct_derivative_ne_zero x hs i
  have hh := (contDiffAt_spectralChartAdjugateColumn i j _ hsimple).mul
    ((contDiffAt_spectralChartAdjugateColumn i i _ hsimple).inv hn)
  convert hh using 1
  funext z
  exact div_eq_mul_inv _ _


/-- The i-th chart component is one whenever the normalizing cofactor is
nonzero. -/
theorem spectralChartEigenvector_self {n : ℕ} (i : Fin n) (z : MatrixDriver n → ℝ)
    (h : spectralChartAdjugateColumn i i z ≠ 0) :
    spectralChartEigenvector i i z = 1 := div_self h

/-- The concrete adjugate chart is a genuine eigenvector wherever normalized.
The identity remains valid even where its normalizing cofactor vanishes. -/
theorem spectralChartEigenvector_eigenpair {n : ℕ} (i j : Fin n)
    (z : MatrixDriver n → ℝ) :
    ∑ k, spectralChartProjection z j k * spectralChartEigenvector i k z =
      (spectralChartEigenvalue i z : ℂ) * spectralChartEigenvector i j z := by
  let B := Matrix.diagonal (fun _ : Fin n => (spectralChartEigenvalue i z : ℂ)) -
    spectralChartProjection z
  have hh := congrArg (fun A : ComplexMatrix n => A j i) (Matrix.mul_adjugate B)
  rw [spectralChartCharacteristic_det_eigenvalue z i] at hh
  simp only [zero_smul, Matrix.zero_apply, Matrix.mul_apply, B, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_mul, Matrix.mul_apply] at hh
  have he : ∑ k, spectralChartProjection z j k * spectralChartAdjugateColumn i k z =
      (spectralChartEigenvalue i z : ℂ) * spectralChartAdjugateColumn i j z := by
    simpa [spectralChartAdjugateColumn, Matrix.diagonal_apply] using (sub_eq_zero.mp hh).symm
  simp only [spectralChartEigenvector, ← mul_div_assoc, ← Finset.sum_div, he]

end GLNSpde
