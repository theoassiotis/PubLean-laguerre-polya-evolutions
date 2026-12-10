import ISDE.Finite.HuaPickrellMatrixCoefficients
import ISDE.Finite.MatrixEigenvalueGenerator
import MatrixBougerol.HuaPickrellInfinitesimalInvarianceNoise

/-! The diagonalized real-driver coefficients of the Hua–Pickrell matrix
equation, expressed on the simple-spectrum locus. -/

open Finset Matrix
open scoped BigOperators ContDiff MatrixOrder Matrix.Norms.L2Operator

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianDiagonal hermitianConjugate_coe)
open MatrixBougerol HuaPickrellInfinitesimalInvariance
open MatrixBougerol.SDECoefficients (diffusionDirection gramDiffusionRoot)

variable {N : ℕ}

private theorem conj_gramDiffusionRoot (U : Matrix.unitaryGroup (Fin N) ℂ) (A : ComplexMatrix N) :
    Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U (gramDiffusionRoot A) =
      gramDiffusionRoot (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U A) := by
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  have hF (T : ComplexMatrix N) : F (1 + star T * T) = 1 + star (F T) * F T := by
    simp only [map_add, map_one, map_mul, map_star]
  have hPos (T : ComplexMatrix N) : 0 ≤ 1 + star T * T :=
    add_nonneg zero_le_one (star_mul_self_nonneg T)
  change F (gramDiffusionRoot A) = gramDiffusionRoot (F A)
  unfold gramDiffusionRoot
  simp only [← star_eq_conjTranspose, map_smul]
  congr 1
  rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc, ← hF]
  exact F.toStarAlgHom.map_cfc NNReal.sqrt (1 + star A * A)
    NNReal.continuous_sqrt.continuousOn
    (by change Continuous fun X => (U : ComplexMatrix N) * X * (U : ComplexMatrix N)ᴴ; fun_prop)
    (hPos A) (hF A ▸ hPos (F A))

private theorem conj_diffusionDirection (U : Matrix.unitaryGroup (Fin N) ℂ)
    (E A : ComplexMatrix N) :
    Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U (diffusionDirection E A) =
      diffusionDirection (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U E)
        (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U A) := by
  unfold diffusionDirection
  simp only [← star_eq_conjTranspose, map_add, map_mul, map_star, conj_gramDiffusionRoot]

private theorem conj_driftState (s : ℂ) (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Hermitian N) :
    hermitianConjugate U (driftState s H) = driftState s (hermitianConjugate U H) := by
  let F := Unitary.conjStarAlgAut ℂ (ComplexMatrix N) U
  apply Subtype.ext
  simp only [driftState_coe, hermitianConjugate_coe]
  change F (SDECoefficients.drift s (H : ComplexMatrix N)) =
    SDECoefficients.drift s (F (H : ComplexMatrix N))
  have ht (A : ComplexMatrix N) : Matrix.trace (F A) = Matrix.trace A := by
    change Matrix.trace ((U : ComplexMatrix N) * A * (U : ComplexMatrix N)ᴴ) = _
    rw [Matrix.trace_mul_cycle, ← star_eq_conjTranspose, Unitary.coe_star_mul_self, one_mul]
  unfold SDECoefficients.drift
  simp only [map_add, map_smul, map_one, ht]

private theorem conj_noiseState_sum (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Hermitian N)
    (u : MatrixDriver N) :
    hermitianConjugate U (noiseState H u) = ∑ a : MatrixDriver N, unitaryDriverCoefficient U a u •
      noiseState (hermitianConjugate U H) a := by
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  let A := F (H : ComplexMatrix N)
  apply Subtype.ext
  change F (diffusionDirection (matrixDirection u) (H : ComplexMatrix N)) =
    (∑ a : MatrixDriver N, unitaryDriverCoefficient U a u •
      noiseState (hermitianConjugate U H) a : Hermitian N).val
  rw [conj_diffusionDirection]
  have hbasis : (∑ a : MatrixDriver N, unitaryDriverCoefficient U a u • matrixDirection a) =
      F (matrixDirection u) := by
    rw [sum_smul_matrixDirection]
    exact MatrixBougerol.MultiplicativeCoordinates.matrixOfCoordinates_coordinatesOfMatrix _
  rw [← show _ = F (matrixDirection u) from hbasis]
  change diffusionDirection (∑ a : MatrixDriver N, unitaryDriverCoefficient U a u •
    matrixDirection a) A = HermitianDeterminantPhase.inclusion N
      (∑ a : MatrixDriver N, unitaryDriverCoefficient U a u •
        noiseState (hermitianConjugate U H) a)
  simp only [map_sum, map_smul]
  change _ = ∑ a : MatrixDriver N, unitaryDriverCoefficient U a u •
    diffusionDirection (matrixDirection a) A
  unfold diffusionDirection
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← star_eq_conjTranspose, star_sum,
    star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_add, Finset.sum_add_distrib]

private theorem noiseState_sum_conjugate (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Hermitian N)
    (Q : Hermitian N →L[ℝ] Hermitian N →L[ℝ] ℝ) :
    (∑ u : MatrixDriver N, Q (hermitianConjugate U (noiseState H u))
      (hermitianConjugate U (noiseState H u))) =
      ∑ u : MatrixDriver N, Q (noiseState (hermitianConjugate U H) u)
        (noiseState (hermitianConjugate U H) u) := by
  simp_rw [conj_noiseState_sum U H]
  exact sum_bilinear_of_orthogonal Q _ _ (sum_unitaryDriverCoefficient_mul U)

/-- The real matrix Brownian coefficient in a simple ordered eigenvalue. -/
noncomputable def huaPickrellSpectralNoise (H : Hermitian N) (i : Fin N) (u : MatrixDriver N) : ℝ :=
  fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) H (noiseState H u)

/-- The spectral covariance of equation (6) on the entire simple locus. -/
theorem huaPickrell_spectralNoise_covariance (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i j : Fin N) :
    (∑ u : MatrixDriver N, huaPickrellSpectralNoise H i u * huaPickrellSpectralNoise H j u) =
      if i = j then 2 * (1 + (orderedHermitianEigenvalues H i) ^ 2) else 0 := by
  let x := orderedHermitianEigenvalues H
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let L := hermitianConjugate U H
  let D (k : Fin N) := fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K k) L
  let Q := (D i).smulRight (D j)
  have hconj (u : MatrixDriver N) :
      huaPickrellSpectralNoise H i u * huaPickrellSpectralNoise H j u =
        Q (hermitianConjugate U (noiseState H u)) (hermitianConjugate U (noiseState H u)) := by
    rw [huaPickrellSpectralNoise, huaPickrellSpectralNoise,
      (spectral_fderiv_conjugate H (noiseState H u) hH i U).1,
      (spectral_fderiv_conjugate H (noiseState H u) hH j U).1]
    rfl
  have hDiag : StrictAnti (orderedHermitianEigenvalues (hermitianDiagonal x)) := by
    rw [orderedHermitianEigenvalues_diagonal x hH.antitone]
    exact hH
  have hFirst (k : Fin N) (A : Hermitian N) :
      fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K k) (hermitianDiagonal x) A =
        (A.val k k).re := by
    rw [← deriv_eigenvalueAlong_zero _ A hDiag k]
    exact (deriv_eigenvalueAlong_diagonal x hH A k).1.deriv
  simp_rw [hconj]
  rw [noiseState_sum_conjugate U H Q]
  dsimp only [Q, D, L]
  rw [hU]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
  change (∑ u : MatrixDriver N,
    fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) (hermitianDiagonal x)
      (noiseState (hermitianDiagonal x) u) *
    fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K j) (hermitianDiagonal x)
      (noiseState (hermitianDiagonal x) u)) = _
  simp_rw [hFirst]
  change (∑ u : MatrixDriver N,
    ((noiseState (hermitianDiagonal x) u : ComplexMatrix N) i i).re *
    ((noiseState (hermitianDiagonal x) u : ComplexMatrix N) j j).re) = _
  simp_rw [noiseState_coe_eq_paper]
  have hs (r : ℝ) : HuaPickrell.sigma r ^ 2 = 2 * (1 + r ^ 2) := by
    rw [HuaPickrell.sigma, HuaPickrell.a, Real.sq_sqrt (by positivity)]
  simpa only [hs, Equation6L2Construction.paperDiffusion] using
    huaPickrell_matrixNoiseDiagonal_covariance x i j

/-- The real Itô generator of the matrix SDE on a simple ordered eigenvalue. -/
theorem huaPickrell_spectralGenerator (s : ℂ) (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    let x := orderedHermitianEigenvalues H
    noiseGenerator s (fun K : Hermitian N => orderedHermitianEigenvalues K i) H =
      HuaPickrell.drift s N (x i) + ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j) := by
  let x := orderedHermitianEigenvalues H
  let f := fun K : Hermitian N => orderedHermitianEigenvalues K i
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let L := hermitianConjugate U H
  let Q := fderiv ℝ (fderiv ℝ f) L
  have hDiag : StrictAnti (orderedHermitianEigenvalues (hermitianDiagonal x)) := by
    rw [orderedHermitianEigenvalues_diagonal x hH.antitone]
    exact hH
  have hFirst (A : Hermitian N) :
      fderiv ℝ f (hermitianDiagonal x) A = (A.val i i).re := by
    rw [← deriv_eigenvalueAlong_zero _ A hDiag i]
    exact (deriv_eigenvalueAlong_diagonal x hH A i).1.deriv
  have hSecond (A : Hermitian N) :
      fderiv ℝ (fderiv ℝ f) (hermitianDiagonal x) A A =
        2 * ∑ j ∈ univ.erase i, ‖A.val i j‖ ^ 2 / (x i - x j) := by
    rw [← deriv_deriv_eigenvalueAlong_eq_fderiv _ A hDiag i]
    exact (deriv_eigenvalueAlong_diagonal x hH A i).2.deriv
  have hQuad :
      (∑ u : MatrixDriver N, fderiv ℝ (fderiv ℝ f) H (noiseState H u) (noiseState H u)) =
        ∑ u : MatrixDriver N, Q (noiseState L u) (noiseState L u) := by
    calc
      _ = ∑ u, Q (hermitianConjugate U (noiseState H u)) (hermitianConjugate U (noiseState H u)) :=
        Finset.sum_congr rfl fun u _ => (spectral_fderiv_conjugate H (noiseState H u) hH i U).2
      _ = _ := noiseState_sum_conjugate U H Q
  change fderiv ℝ f H (driftState s H) + (1 / 2 : ℝ) * _ = _
  rw [(spectral_fderiv_conjugate H (driftState s H) hH i U).1, conj_driftState, hQuad]
  dsimp only [Q, L]
  rw [hU]
  change fderiv ℝ f (hermitianDiagonal x) (driftState s (hermitianDiagonal x)) +
    (1 / 2 : ℝ) * (∑ u : MatrixDriver N, fderiv ℝ (fderiv ℝ f) (hermitianDiagonal x)
      (noiseState (hermitianDiagonal x) u) (noiseState (hermitianDiagonal x) u)) = _
  rw [hFirst]
  simp_rw [hSecond]
  change ((driftState s (hermitianDiagonal x) : ComplexMatrix N) i i).re +
    (1 / 2 : ℝ) * (∑ u : MatrixDriver N, 2 * ∑ j ∈ univ.erase i,
      ‖(noiseState (hermitianDiagonal x) u : ComplexMatrix N) i j‖ ^ 2 / (x i - x j)) = _
  simp_rw [driftState_coe, noiseState_coe_eq_paper]
  rw [← Finset.mul_sum, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
    Finset.sum_comm]
  simp_rw [← Finset.sum_div]
  exact huaPickrell_matrixEigenvalueDrift_diagonal s x hH.injective i

end ISDE.Finite
