module

public import GLNSpde.Finite.MatrixGLSpectralChartDeterminant
public import MatrixBougerol.Equation6CoordinateLipschitz

/-! Exact linear representation of the Hermitian characteristic matrix and
its genuine real Fréchet derivative. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff Matrix.Norms.L2Operator
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MatrixDetDifferential

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

noncomputable def spectralChartProjectionLinear (n : ℕ) : (MatrixDriver n → ℝ) →L[ℝ] ComplexMatrix n :=
  MatrixBougerol.Equation6CoordinateLipschitz.projectedMatrix

@[simp] theorem spectralChartProjectionLinear_apply {n : ℕ} (z : MatrixDriver n → ℝ) :
    spectralChartProjectionLinear n z = spectralChartProjection z := rfl

noncomputable def spectralChartDiagonalLinear (n : ℕ) : ℝ →L[ℝ] ComplexMatrix n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ComplexMatrix n)

@[simp] theorem spectralChartDiagonalLinear_apply {n : ℕ} (t : ℝ) :
    spectralChartDiagonalLinear n t = Matrix.diagonal (fun _ => (t : ℂ)) := by
  ext i j
  by_cases hij : i = j <;> simp [spectralChartDiagonalLinear, Matrix.diagonal_apply, hij]

noncomputable def spectralChartCharacteristicLinear (n : ℕ) :
    ((MatrixDriver n → ℝ) × ℝ) →L[ℝ] ComplexMatrix n :=
  (spectralChartDiagonalLinear n).comp (ContinuousLinearMap.snd ℝ _ _) -
    (spectralChartProjectionLinear n).comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] theorem spectralChartCharacteristicLinear_apply {n : ℕ} (q : (MatrixDriver n → ℝ) × ℝ) :
    spectralChartCharacteristicLinear n q = Matrix.diagonal (fun _ => (q.2 : ℂ)) - spectralChartProjection q.1 := by
  simp [spectralChartCharacteristicLinear]

noncomputable def spectralChartEquationDifferential {n : ℕ} (q : (MatrixDriver n → ℝ) × ℝ) :
    ((MatrixDriver n → ℝ) × ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((detDifferential (spectralChartCharacteristicLinear n q)).restrictScalars ℝ).comp
    (spectralChartCharacteristicLinear n))

/-- The characteristic equation's real differential is an actual checked
determinant differential, not a supplied perturbation formula. -/
theorem hasFDerivAt_spectralChartEquation {n : ℕ} (q : (MatrixDriver n → ℝ) × ℝ) :
    HasFDerivAt spectralChartEquation (spectralChartEquationDifferential q) q := by
  have hd : HasFDerivAt (Matrix.det : ComplexMatrix n → ℂ)
      ((detDifferential (spectralChartCharacteristicLinear n q)).restrictScalars ℝ)
      (spectralChartCharacteristicLinear n q) :=
    HasFDerivAt.restrictScalars ℝ (E := ComplexMatrix n) (F := ℂ)
      (hasFDerivAt_det (spectralChartCharacteristicLinear n q))
  have hg : HasFDerivAt (fun p => Matrix.det (spectralChartCharacteristicLinear n p))
      (((detDifferential (spectralChartCharacteristicLinear n q)).restrictScalars ℝ).comp
        (spectralChartCharacteristicLinear n)) q :=
    hd.comp q (spectralChartCharacteristicLinear n).hasFDerivAt
  have hh := Complex.reCLM.hasFDerivAt.comp q hg
  convert hh using 1
  · funext q
    simp [spectralChartEquation]
  · simp [spectralChartEquationDifferential, ContinuousLinearMap.comp_assoc]

@[simp] theorem spectralChartEquationDifferential_apply {n : ℕ}
    (q v : (MatrixDriver n → ℝ) × ℝ) :
    spectralChartEquationDifferential q v =
      (detDifferential (Matrix.diagonal (fun _ => (q.2 : ℂ)) - spectralChartProjection q.1)
        (Matrix.diagonal (fun _ => (v.2 : ℂ)) - spectralChartProjection v.1)).re := by
  simp [spectralChartEquationDifferential]

end GLNSpde
