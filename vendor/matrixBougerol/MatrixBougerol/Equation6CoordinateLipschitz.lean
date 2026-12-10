module

public import MatrixBougerol.SDECoefficients
public import MatrixBougerol.HermitianFunctionalLipschitz
public import MatrixBougerol.MultiplicativeCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Global real-coordinate regularity of equation (6)

The ambient extension first takes the literal Hermitian projection. Its
restriction to Hermitian states is exactly the source drift and diffusion.
All norm-comparison constants are norms of explicit finite-dimensional maps.
-/

@[expose] public section

open Matrix
open scoped NNReal BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.HermitianFunctionalLipschitz

namespace MatrixBougerol.Equation6CoordinateLipschitz

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixLinear : (n × n × Bool → ℝ) →L[ℝ] Matrix n n ℂ :=
  ({ toFun := matrixOfCoordinates
     map_add' z w := by ext i j; apply Complex.ext <;> rfl
     map_smul' r z := by ext i j; apply Complex.ext <;> simp [matrixOfCoordinates, Complex.real_smul] } :
    (n × n × Bool → ℝ) →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap

noncomputable def coordinatesLinear : Matrix n n ℂ →L[ℝ] (n × n × Bool → ℝ) :=
  ({ toFun := coordinatesOfMatrix
     map_add' A B := by
       funext ⟨i,j,b⟩; cases b <;> simp [coordinatesOfMatrix]
     map_smul' r A := by
       funext ⟨i,j,b⟩; cases b <;> simp [coordinatesOfMatrix, Complex.real_smul] } :
    Matrix n n ℂ →ₗ[ℝ] (n × n × Bool → ℝ)).toContinuousLinearMap

noncomputable def euclideanCoordinates : Matrix n n ℂ →L[ℝ] EuclideanSpace ℝ (n × n × Bool) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n × n × Bool => ℝ)).symm.toContinuousLinearMap.comp
    coordinatesLinear

noncomputable def fromEuclidean : EuclideanSpace ℝ (n × n × Bool) →L[ℝ] Matrix n n ℂ :=
  matrixLinear.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n × n × Bool => ℝ)).toContinuousLinearMap

omit [DecidableEq n] in
lemma fromEuclidean_coordinates (A : Matrix n n ℂ) : fromEuclidean (euclideanCoordinates A) = A :=
  matrixOfCoordinates_coordinatesOfMatrix A

omit [DecidableEq n] in
lemma euclideanCoordinates_norm_sq (A : Matrix n n ℂ) :
    ‖euclideanCoordinates A‖ ^ 2 = matrixEnergy A := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [euclideanCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, matrixEnergy]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (A i j).im ^ 2 + (A i j).re ^ 2 = ‖A i j‖ ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

noncomputable def hermitianProjection (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • (A + Aᴴ)

omit [Fintype n] [DecidableEq n] in
lemma hermitianProjection_isHermitian (A : Matrix n n ℂ) : (hermitianProjection A).IsHermitian := by
  show (hermitianProjection A)ᴴ = hermitianProjection A
  simp [hermitianProjection, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

omit [Fintype n] [DecidableEq n] in
lemma hermitianProjection_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) : hermitianProjection A = A := by
  rw [hermitianProjection, hA.eq, ← two_smul ℝ A, smul_smul]
  norm_num

noncomputable def projectionLinear : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ({ toFun := hermitianProjection
     map_add' A B := by
       simp only [hermitianProjection, Matrix.conjTranspose_add, smul_add]
       abel
     map_smul' r A := by
       simp [hermitianProjection, Matrix.conjTranspose_smul, smul_add, smul_smul, mul_comm] } :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap

noncomputable def projectedMatrix : (n × n × Bool → ℝ) →L[ℝ] Matrix n n ℂ :=
  projectionLinear.comp matrixLinear

noncomputable def projectedEuclidean : (n × n × Bool → ℝ) →L[ℝ] EuclideanSpace ℝ (n × n × Bool) :=
  euclideanCoordinates.comp projectedMatrix

noncomputable def diffusionRoot (z : n × n × Bool → ℝ) : Matrix n n ℂ :=
  CFC.sqrt ((1 / 2 : ℝ) • (1 + projectedMatrix z ^ 2))

noncomputable def rootCoordinates (z : n × n × Bool → ℝ) : EuclideanSpace ℝ (n × n × Bool) :=
  euclideanCoordinates (diffusionRoot z)

lemma lipschitzWith_rootCoordinates :
    LipschitzWith ‖(projectedEuclidean (n := n))‖₊ (rootCoordinates (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, coe_nnnorm]
  have he := huaPickrell_sqrt_energy_le (projectedMatrix z) (projectedMatrix w)
    (hermitianProjection_isHermitian _) (hermitianProjection_isHermitian _)
  rw [← euclideanCoordinates_norm_sq, ← euclideanCoordinates_norm_sq] at he
  have hi : euclideanCoordinates (projectedMatrix z - projectedMatrix w) = projectedEuclidean (z-w) := by
    rw [map_sub, map_sub]
    rfl
  rw [hi, map_sub] at he
  have hb := projectedEuclidean.le_opNorm (z-w)
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change ‖rootCoordinates z - rootCoordinates w‖ ^ 2 ≤ _
  change ‖rootCoordinates z - rootCoordinates w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖projectedEuclidean (z-w)‖ ^ 2 at he
  nlinarith only [he, hb2, sq_nonneg ‖projectedEuclidean (z-w)‖]

noncomputable def coordinatesFamilyLinear :
    (n × n × Bool → Matrix n n ℂ) →L[ℝ] (n × n × Bool → n × n × Bool → ℝ) :=
  ContinuousLinearMap.pi fun a => coordinatesLinear.comp (ContinuousLinearMap.proj a)

noncomputable def diffusionLinear : EuclideanSpace ℝ (n × n × Bool) →L[ℝ]
    (n × n × Bool → n × n × Bool → ℝ) :=
  coordinatesFamilyLinear.comp
    ((SDECoefficients.symmetrizeFamilyLinear (NoiseAlgebra.direction (n := n))).comp fromEuclidean)

noncomputable def diffusionFamily (z : n × n × Bool → ℝ) : n × n × Bool → n × n × Bool → ℝ :=
  fun a => coordinatesOfMatrix (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) (projectedMatrix z))

lemma diffusionFamily_eq_linear_root (z : n × n × Bool → ℝ) :
    diffusionFamily z = diffusionLinear (rootCoordinates z) := by
  funext a c
  change coordinatesOfMatrix (NoiseAlgebra.direction a * SDECoefficients.gramDiffusionRoot (projectedMatrix z) +
      SDECoefficients.gramDiffusionRoot (projectedMatrix z) * (NoiseAlgebra.direction a)ᴴ) c =
    coordinatesOfMatrix (NoiseAlgebra.direction a * fromEuclidean (euclideanCoordinates (diffusionRoot z)) +
      fromEuclidean (euclideanCoordinates (diffusionRoot z)) * (NoiseAlgebra.direction a)ᴴ) c
  rw [fromEuclidean_coordinates, SDECoefficients.gramDiffusionRoot_eq_paper (projectedMatrix z) (hermitianProjection_isHermitian _)]
  rfl

noncomputable def diffusionLipschitz : ℝ≥0 :=
  ‖(diffusionLinear (n := n))‖₊ * ‖(projectedEuclidean (n := n))‖₊

lemma lipschitzWith_diffusionFamily : LipschitzWith (diffusionLipschitz (n := n)) (diffusionFamily (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, diffusionLipschitz, NNReal.coe_mul, coe_nnnorm]
  rw [diffusionFamily_eq_linear_root, diffusionFamily_eq_linear_root, ← map_sub]
  have hroot := lipschitzWith_rootCoordinates.norm_sub_le z w
  have hlin : ‖diffusionLinear (rootCoordinates z - rootCoordinates w)‖ ≤
      ‖(diffusionLinear (n := n))‖ * ‖rootCoordinates z - rootCoordinates w‖ :=
    (diffusionLinear (n := n)).le_opNorm (rootCoordinates z - rootCoordinates w)
  calc
    _ ≤ ‖(diffusionLinear (n := n))‖ * ‖rootCoordinates z - rootCoordinates w‖ := hlin
    _ ≤ ‖(diffusionLinear (n := n))‖ * (‖(projectedEuclidean (n := n))‖ * ‖z-w‖) :=
      mul_le_mul_of_nonneg_left hroot (norm_nonneg _)
    _ = _ := by ring

noncomputable def drift (s : ℂ) (z : n × n × Bool → ℝ) : n × n × Bool → ℝ :=
  coordinatesOfMatrix (SDECoefficients.drift s (projectedMatrix z))

noncomputable def driftLinear (s : ℂ) : (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  coordinatesLinear.comp ((SDECoefficients.driftLinearMap s).comp projectedMatrix)

noncomputable def driftLipschitz (s : ℂ) : ℝ≥0 := ‖(driftLinear (n := n) s)‖₊

lemma drift_sub (s : ℂ) (z w : n × n × Bool → ℝ) :
    drift s z - drift s w = driftLinear s (z-w) := by
  change coordinatesLinear (SDECoefficients.drift s (projectedMatrix z)) -
    coordinatesLinear (SDECoefficients.drift s (projectedMatrix w)) = _
  rw [← map_sub, SDECoefficients.drift_eq_linear_add_const,
    SDECoefficients.drift_eq_linear_add_const, add_sub_add_right_eq_sub, ← map_sub]
  change coordinatesLinear ((SDECoefficients.driftLinearMap s) (projectedMatrix z - projectedMatrix w)) =
    coordinatesLinear ((SDECoefficients.driftLinearMap s) (projectedMatrix (z-w)))
  simp only [map_sub]

lemma lipschitzWith_drift (s : ℂ) : LipschitzWith (driftLipschitz (n := n) s) (drift (n := n) s) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, driftLipschitz, coe_nnnorm]
  rw [drift_sub]
  exact (driftLinear (n := n) s).le_opNorm (z-w)

noncomputable def diffusion (z : n × n × Bool → ℝ) (c a : n × n × Bool) : ℝ := diffusionFamily z a c

lemma lipschitzWith_drift_coordinate (s : ℂ) (c : n × n × Bool) :
    LipschitzWith (driftLipschitz (n := n) s) (fun z => drift s z c) := by
  simpa only [one_mul, Function.comp_def] using (LipschitzWith.eval c).comp (lipschitzWith_drift s)

lemma lipschitzWith_diffusion_coordinate (c a : n × n × Bool) :
    LipschitzWith (diffusionLipschitz (n := n)) (fun z => diffusion z c a) := by
  simpa only [one_mul, Function.comp_def, diffusion] using
    (LipschitzWith.eval c).comp ((LipschitzWith.eval a).comp lipschitzWith_diffusionFamily)

omit [DecidableEq n] in
lemma projectedMatrix_eq_of_isHermitian (z : n × n × Bool → ℝ)
    (hz : (matrixOfCoordinates z).IsHermitian) : projectedMatrix z = matrixOfCoordinates z :=
  hermitianProjection_eq _ hz

lemma drift_eq_source (s : ℂ) (z : n × n × Bool → ℝ)
    (hz : (matrixOfCoordinates z).IsHermitian) :
    drift s z = coordinatesOfMatrix (SDECoefficients.drift s (matrixOfCoordinates z)) := by
  rw [drift, projectedMatrix_eq_of_isHermitian z hz]

lemma diffusion_eq_source (z : n × n × Bool → ℝ) (hz : (matrixOfCoordinates z).IsHermitian)
    (c a : n × n × Bool) : diffusion z c a = coordinatesOfMatrix
      (NoiseAlgebra.direction a * CFC.sqrt ((1 / 2 : ℝ) • (1 + matrixOfCoordinates z ^ 2)) +
        CFC.sqrt ((1 / 2 : ℝ) • (1 + matrixOfCoordinates z ^ 2)) * (NoiseAlgebra.direction a)ᴴ) c := by
  unfold diffusion diffusionFamily
  rw [projectedMatrix_eq_of_isHermitian z hz, SDECoefficients.diffusionDirection_eq_paper _ _ hz]

lemma drift_isHermitian (s : ℂ) (z : n × n × Bool → ℝ) :
    (matrixOfCoordinates (drift s z)).IsHermitian := by
  rw [drift, matrixOfCoordinates_coordinatesOfMatrix]
  exact SDECoefficients.drift_isHermitian s _ (hermitianProjection_isHermitian _)

lemma diffusion_isHermitian (z : n × n × Bool → ℝ) (a : n × n × Bool) :
    (matrixOfCoordinates (fun c => diffusion z c a)).IsHermitian := by
  change (matrixOfCoordinates (coordinatesOfMatrix _)).IsHermitian
  rw [matrixOfCoordinates_coordinatesOfMatrix]
  exact SDECoefficients.diffusionDirection_isHermitian _ _

omit [Fintype n] [DecidableEq n] in
lemma growth_of_lipschitz {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (L : ℝ≥0) (hf : LipschitzWith L f) (z : E) :
    ‖f z‖ ≤ ((L + ‖f 0‖₊ : ℝ≥0) : ℝ) * (1 + ‖z‖) := by
  have h := hf.norm_sub_le z 0
  rw [sub_zero] at h
  have hg : ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f z - f 0) (f 0)
  simp only [NNReal.coe_add, coe_nnnorm]
  nlinarith only [h, hg, norm_nonneg z, norm_nonneg (f 0), L.coe_nonneg,
    mul_nonneg (norm_nonneg (f 0)) (norm_nonneg z)]

noncomputable def driftGrowth (s : ℂ) : ℝ≥0 := driftLipschitz (n := n) s + ‖drift (n := n) s 0‖₊
noncomputable def diffusionGrowth : ℝ≥0 := diffusionLipschitz (n := n) + ‖diffusionFamily (n := n) 0‖₊

lemma drift_growth (s : ℂ) (z : n × n × Bool → ℝ) (c : n × n × Bool) :
    ‖drift s z c‖ ≤ (driftGrowth (n := n) s : ℝ) * (1 + ‖z‖) :=
  (norm_le_pi_norm (drift s z) c).trans (growth_of_lipschitz _ _ (lipschitzWith_drift s) z)

lemma diffusion_growth (z : n × n × Bool → ℝ) (c a : n × n × Bool) :
    ‖diffusion z c a‖ ≤ (diffusionGrowth (n := n) : ℝ) * (1 + ‖z‖) :=
  ((norm_le_pi_norm (diffusionFamily z a) c).trans (norm_le_pi_norm (diffusionFamily z) a)).trans
    (growth_of_lipschitz _ _ lipschitzWith_diffusionFamily z)

end MatrixBougerol.Equation6CoordinateLipschitz
