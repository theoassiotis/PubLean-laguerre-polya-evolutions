import ISDE.Finite.MatrixC2Ito
import ISDE.Finite.MatrixEigenvalueGenerator

/-! Transfer the checked Hermitian spectral derivatives to the real
coordinates of the actual matrix solution. -/

open Filter Finset Set Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

namespace ISDE.Finite

set_option backward.isDefEq.respectTransparency false

private theorem fderiv_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (S : E →L[ℝ] F) (f : F → ℝ) (z : E)
    (hf : DifferentiableAt ℝ f (S z)) :
    fderiv ℝ (f ∘ S) z = (fderiv ℝ f (S z)).comp S :=
  (hf.hasFDerivAt.comp z S.hasFDerivAt).fderiv

private theorem hessian_comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (S : E →L[ℝ] F) (f : F → ℝ) (z v w : E)
    (hf : ContDiffAt ℝ 2 f (S z)) :
    fderiv ℝ (fderiv ℝ (f ∘ S)) z v w =
      fderiv ℝ (fderiv ℝ f) (S z) (S v) (S w) := by
  let C : (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E F ℝ).flip S
  have hc : ∀ᶠ u in 𝓝 z, fderiv ℝ (f ∘ S) u = C (fderiv ℝ f (S u)) := by
    filter_upwards [S.continuous.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with u hu
    exact fderiv_comp_linear S f u (hu.differentiableAt (by norm_num))
  rw [Filter.EventuallyEq.fderiv_eq hc]
  have hF : DifferentiableAt ℝ (fderiv ℝ f) (S z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (C.hasFDerivAt.comp z (hF.hasFDerivAt.comp z S.hasFDerivAt)).fderiv
  change (fderiv ℝ (C ∘ fderiv ℝ f ∘ S) z) v w = _
  rw [hd]
  rfl

/-- The i-th decreasing eigenvalue as an observable of the coordinates in (74). -/
noncomputable def matrixCoordinateEigenvalue {N : ℕ} (i : Fin N) (z : MatrixCoordinates N) : ℝ :=
  orderedHermitianEigenvalues ((matrixCoordinates N).symm z) i

theorem continuous_matrixCoordinateEigenvalue {N : ℕ} (i : Fin N) :
    Continuous (matrixCoordinateEigenvalue i) :=
  ((continuous_apply i).comp continuous_orderedHermitianEigenvalues).comp (matrixCoordinates N).symm.continuous

theorem isOpen_matrixCoordinateSimple {N : ℕ} :
    IsOpen {z : MatrixCoordinates N | StrictAnti (fun i => matrixCoordinateEigenvalue i z)} := by
  rw [show {z : MatrixCoordinates N | StrictAnti (fun i => matrixCoordinateEigenvalue i z)} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i < j,
        {z : MatrixCoordinates N | matrixCoordinateEigenvalue j z < matrixCoordinateEigenvalue i z} by
    ext z
    simp [StrictAnti]]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_matrixCoordinateEigenvalue j)
      (continuous_matrixCoordinateEigenvalue i)

theorem contDiffAt_matrixCoordinateEigenvalue {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (fun i => matrixCoordinateEigenvalue i z)) (i : Fin N) :
    ContDiffAt ℝ ∞ (matrixCoordinateEigenvalue i) z := by
  change ContDiffAt ℝ ∞
    ((fun K : Hermitian N => orderedHermitianEigenvalues K i) ∘ (matrixCoordinates N).symm) z
  exact (contDiffAt_orderedHermitianEigenvalue _ hz i).comp z
    (matrixCoordinates N).symm.contDiff.contDiffAt

/-- The matrix-noise coefficient for the spectral observable in real coordinates. -/
theorem coordinateTestNoise_eigenvalue {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (fun i => matrixCoordinateEigenvalue i z)) (i : Fin N) (u : MatrixDriverIndex N) :
    matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) z u =
      spectralNoise ((matrixCoordinates N).symm z) i (matrixDriver N u) := by
  let S := (matrixCoordinates N).symm.toContinuousLinearMap
  let f (H : Hermitian N) := orderedHermitianEigenvalues H i
  change fderiv ℝ (f ∘ S) z (fun k => noiseCoordinate z k u) = _
  rw [fderiv_comp_linear S f z ((contDiffAt_orderedHermitianEigenvalue _ hz i).differentiableAt (by simp))]
  change fderiv ℝ f (S z) ((matrixCoordinates N).symm ((matrixCoordinates N)
    (matrixNoiseLinear (matrixDirection (matrixDriver N u)) ((matrixCoordinates N).symm z)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The matrix Itô generator of the spectral observable is the exact
unscaled particle drift in equation (4). -/
theorem coordinateTestGenerator_eigenvalue {N : ℕ} (η : ℝ) (z : MatrixCoordinates N)
    (hz : StrictAnti (fun i => matrixCoordinateEigenvalue i z)) (i : Fin N) :
    matrixCoordinateTestGenerator η (matrixCoordinateEigenvalue i) z =
      unscaledInteractingDrift η (fun k => matrixCoordinateEigenvalue k z) i := by
  let H := (matrixCoordinates N).symm z
  let S := (matrixCoordinates N).symm.toContinuousLinearMap
  let f (K : Hermitian N) := orderedHermitianEigenvalues K i
  have hf : ContDiffAt ℝ 2 f (S z) :=
    (contDiffAt_orderedHermitianEigenvalue H hz i).of_le (by simp)
  let A (u : MatrixDriverIndex N) := fun k => noiseCoordinate z k u
  change fderiv ℝ (f ∘ S) z (driftCoordinate η z) +
    (1 / 2 : ℝ) * ∑ u, fderiv ℝ (fderiv ℝ (f ∘ S)) z (A u) (A u) = _
  rw [fderiv_comp_linear S f z (hf.differentiableAt (by simp))]
  simp_rw [hessian_comp_linear S f z _ _ hf]
  have hb : S (driftCoordinate η z) = matrixDrift η H :=
    (matrixCoordinates N).symm_apply_apply _
  have ha (u : MatrixDriverIndex N) : S (A u) =
      matrixNoiseLinear (matrixDirection (matrixDriver N u)) H :=
    (matrixCoordinates N).symm_apply_apply _
  simp only [ContinuousLinearMap.comp_apply, hb, ha]
  have hsum := (matrixDriver N).sum_comp (fun u => fderiv ℝ (fderiv ℝ f) H
    (matrixNoiseLinear (matrixDirection u) H) (matrixNoiseLinear (matrixDirection u) H))
  change (∑ u : MatrixDriverIndex N, fderiv ℝ (fderiv ℝ f) H
    (matrixNoiseLinear (matrixDirection (matrixDriver N u)) H)
    (matrixNoiseLinear (matrixDirection (matrixDriver N u)) H)) = _ at hsum
  rw [show S z = H by rfl, hsum]
  exact spectralMatrixDrift_eq_unscaledInteractingDrift η H hz i

theorem coordinateTestNoise_eigenvalue_covariance {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (fun i => matrixCoordinateEigenvalue i z)) (i j : Fin N) :
    (∑ u : MatrixDriverIndex N, matrixCoordinateTestNoise (matrixCoordinateEigenvalue i) z u *
        matrixCoordinateTestNoise (matrixCoordinateEigenvalue j) z u) =
      if i = j then (matrixCoordinateEigenvalue i z) ^ 2 else 0 := by
  let H := (matrixCoordinates N).symm z
  simp_rw [coordinateTestNoise_eigenvalue z hz]
  exact ((matrixDriver N).sum_comp (fun u => spectralNoise H i u * spectralNoise H j u)).trans
    (sum_spectralNoise_mul H hz i j)

end ISDE.Finite
