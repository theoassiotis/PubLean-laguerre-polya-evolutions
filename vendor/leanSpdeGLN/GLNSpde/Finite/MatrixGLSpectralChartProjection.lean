module

public import GLNSpde.Finite.MatrixGLSpectralChartRoot
import Mathlib.Analysis.Calculus.ContDiff.Operations





@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Hermitian projection in the receiving real matrix coordinates. -/
noncomputable def spectralChartProjection {n : ℕ} (z : MatrixDriver n → ℝ) : ComplexMatrix n :=
  (1/2 : ℝ) • (matrixOfCoordinates z + (matrixOfCoordinates z)ᴴ)

/-- The projection is Hermitian for every real coordinate vector. -/
theorem spectralChartProjection_isHermitian {n : ℕ} (z : MatrixDriver n → ℝ) :
    (spectralChartProjection z).IsHermitian := by
  change (spectralChartProjection z)ᴴ = spectralChartProjection z
  simp [spectralChartProjection, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

/-- The coordinate projection fixes every Hermitian matrix exactly. -/
theorem spectralChartProjection_coordinates {n : ℕ} (A : ComplexMatrix n) (hA : A.IsHermitian) :
    spectralChartProjection (coordinatesOfMatrix A) = A := by
  rw [spectralChartProjection, matrixOfCoordinates_coordinatesOfMatrix, hA.eq, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Every complex matrix entry reconstructed from the real coordinates is smooth. -/
theorem contDiff_matrixCoordinateEntry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ∞ (fun z : MatrixDriver n → ℝ => matrixOfCoordinates z i j) := by
  have hc : ContDiff ℝ ∞ (fun z : MatrixDriver n → ℝ =>
      (z (i,j,false) : ℂ) + Complex.I * (z (i,j,true) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : MatrixDriver n => ℝ) (i,j,false))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : MatrixDriver n => ℝ) (i,j,true))))
  convert hc using 1
  funext z
  apply Complex.ext <;> simp [matrixOfCoordinates]

/-- The projected Hermitian matrix entries are smooth in the full real carrier. -/
theorem contDiff_spectralChartProjection_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ∞ (fun z : MatrixDriver n → ℝ => spectralChartProjection z i j) := by
  simp only [spectralChartProjection, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
  exact ((contDiff_matrixCoordinateEntry i j).add
    (Complex.conjCLE.contDiff.comp (contDiff_matrixCoordinateEntry j i))).const_smul (1/2 : ℝ)

/-- Projection to the actual reused Hermitian matrix state space. -/
noncomputable def spectralChartHermitian {n : ℕ} (z : MatrixDriver n → ℝ) : OV.MatrixModel.Hermitian n :=
  ⟨spectralChartProjection z, spectralChartProjection_isHermitian z⟩

/-- Projection continuity uses the same entry topology as the imported spectrum. -/
theorem continuous_spectralChartHermitian {n : ℕ} : Continuous (spectralChartHermitian (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (contDiff_spectralChartProjection_entry i j).continuous

/-- The globally defined ordered spectral coordinate of the Hermitian projection. -/
noncomputable def spectralChartEigenvalue {n : ℕ} (i : Fin n) (z : MatrixDriver n → ℝ) : ℝ :=
  (OV.MatrixModel.eigenvalues (spectralChartHermitian z)).x i

/-- Ordered spectral continuity remains valid through all collisions. -/
theorem continuous_spectralChartEigenvalue {n : ℕ} (i : Fin n) : Continuous (spectralChartEigenvalue i) :=
  (OV.Tuple.continuous_entry i).comp ((OV.MatrixModel.continuous_eigenvalues n).comp continuous_spectralChartHermitian)

/-- Real characteristic equation for the Hermitian projection. -/
noncomputable def spectralChartEquation {n : ℕ} (q : (MatrixDriver n → ℝ) × ℝ) : ℝ :=
  (Matrix.det (Matrix.diagonal (fun _ : Fin n => (q.2 : ℂ)) - spectralChartProjection q.1)).re

/-- The characteristic equation is smooth in both matrix coordinates and root. -/
theorem contDiff_spectralChartEquation (n : ℕ) : ContDiff ℝ ∞ (spectralChartEquation (n := n)) := by
  unfold spectralChartEquation
  simp only [Matrix.det_apply]
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  apply ContDiff.sub
  · by_cases hi : σ i = i
    · simp only [Matrix.diagonal_apply_eq, hi]
      exact Complex.ofRealCLM.contDiff.comp contDiff_snd
    · simp only [Matrix.diagonal_apply_ne _ hi]
      exact contDiff_const
  · exact (contDiff_spectralChartProjection_entry (σ i) i).comp contDiff_fst

/-- The real characteristic equation is exactly the product over the actual
ordered eigenvalues, including multiplicities. -/
theorem spectralChartEquation_eq_product {n : ℕ} (z : MatrixDriver n → ℝ) (t : ℝ) :
    spectralChartEquation (z,t) = ∏ j, (t - spectralChartEigenvalue j z) := by
  have hh := congrArg Complex.re (OV.MatrixModel.charpoly_eval_eigenvalues (spectralChartHermitian z) t)
  simpa [spectralChartEquation, Matrix.eval_charpoly, OV.Orbital.rootPolynomial,
    spectralChartEigenvalue, spectralChartHermitian, Matrix.smul_one_eq_diagonal,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    ← Complex.ofReal_sub, ← Complex.ofReal_prod] using hh

/-- Every ordered spectral coordinate solves the characteristic equation. -/
theorem spectralChartEquation_eigenvalue {n : ℕ} (z : MatrixDriver n → ℝ) (i : Fin n) :
    spectralChartEquation (z, spectralChartEigenvalue i z) = 0 := by
  rw [spectralChartEquation_eq_product]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

end GLNSpde
