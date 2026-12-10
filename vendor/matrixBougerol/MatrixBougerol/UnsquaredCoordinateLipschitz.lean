module

public import MatrixBougerol.Equation6CoordinateLipschitz
public import MatrixBougerol.VariationRegularity

/-!
# Global real-coordinate coefficients for the unsquared-root source equation

The extension uses the literal Hermitian projection and is affine on all
real coordinates. Constants are norms of concrete finite-dimensional linear
maps, with no supplied growth profile or moment assumption.
-/

@[expose] public section

open Matrix
open scoped NNReal BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.UnsquaredCoordinateLipschitz

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-linear part of the actual source drift. -/
noncomputable def driftMatrixLinear (ν : ℝ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (-2 * ν) • ContinuousLinearMap.id ℝ (Matrix n n ℂ) +
    (Complex.reCLM.comp ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap).smulRight
      (1 : Matrix n n ℂ)

lemma sourceDrift_eq_affine (ν μ : ℝ) (H : Matrix n n ℂ) :
    sourceDrift ν μ H = driftMatrixLinear ν H + (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ) := by
  change (-2 * ν) • H + (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ) + (Matrix.trace H).re • 1 =
    (-2 * ν) • H + (Matrix.trace H).re • 1 + (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ)
  abel

/-- W has a linear coefficient; the B directions form the separate constant. -/
noncomputable def diffusionMatrixLinear : Matrix n n ℂ →L[ℝ]
    ((Bool × (n × n × Bool)) → Matrix n n ℂ) :=
  ContinuousLinearMap.pi fun a =>
    if a.1 then (-InverseAlgebra.noiseScale) •
      ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)) (NoiseAlgebra.direction a.2) +
        (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (NoiseAlgebra.direction a.2)ᴴ)
    else 0

noncomputable def diffusionMatrixConstant (a : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if a.1 then 0 else hermitianDirection a.2

lemma sourceDiffusion_eq_affine (H : Matrix n n ℂ) (a : Bool × (n × n × Bool)) :
    sourceDiffusion H a = diffusionMatrixLinear H a + diffusionMatrixConstant a := by
  rcases a with ⟨b,j⟩
  cases b <;> simp [sourceDiffusion, diffusionMatrixLinear, diffusionMatrixConstant, smul_add]

noncomputable def taggedCoordinatesLinear :
    ((Bool × (n × n × Bool)) → Matrix n n ℂ) →L[ℝ]
      ((Bool × (n × n × Bool)) → n × n × Bool → ℝ) :=
  ContinuousLinearMap.pi fun a => coordinatesLinear.comp (ContinuousLinearMap.proj a)

noncomputable def drift (ν μ : ℝ) (z : n × n × Bool → ℝ) : n × n × Bool → ℝ :=
  coordinatesOfMatrix (sourceDrift ν μ (projectedMatrix z))

noncomputable def driftLinear (ν : ℝ) : (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  coordinatesLinear.comp ((driftMatrixLinear ν).comp projectedMatrix)

noncomputable def diffusionFamily (z : n × n × Bool → ℝ) :
    (Bool × (n × n × Bool)) → n × n × Bool → ℝ :=
  fun a => coordinatesOfMatrix (sourceDiffusion (projectedMatrix z) a)

noncomputable def diffusionLinear : (n × n × Bool → ℝ) →L[ℝ]
    ((Bool × (n × n × Bool)) → n × n × Bool → ℝ) :=
  taggedCoordinatesLinear.comp (diffusionMatrixLinear.comp projectedMatrix)

noncomputable def diffusionConstant : (Bool × (n × n × Bool)) → n × n × Bool → ℝ :=
  fun a => coordinatesOfMatrix (diffusionMatrixConstant a)

lemma drift_sub (ν μ : ℝ) (z w : n × n × Bool → ℝ) :
    drift ν μ z - drift ν μ w = driftLinear ν (z-w) := by
  change coordinatesLinear (sourceDrift ν μ (projectedMatrix z)) -
    coordinatesLinear (sourceDrift ν μ (projectedMatrix w)) = _
  rw [← map_sub, sourceDrift_eq_affine, sourceDrift_eq_affine, add_sub_add_right_eq_sub]
  simp only [map_sub]
  rfl

lemma diffusionFamily_eq_affine (z : n × n × Bool → ℝ) :
    diffusionFamily z = diffusionLinear z + diffusionConstant := by
  funext a c
  change coordinatesLinear (sourceDiffusion (projectedMatrix z) a) c = _
  rw [sourceDiffusion_eq_affine, map_add]
  rfl

noncomputable def driftLipschitz (ν : ℝ) : ℝ≥0 := ‖(driftLinear (n := n) ν)‖₊
noncomputable def diffusionLipschitz : ℝ≥0 := ‖(diffusionLinear (n := n))‖₊

lemma lipschitzWith_drift (ν μ : ℝ) :
    LipschitzWith (driftLipschitz (n := n) ν) (drift (n := n) ν μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, driftLipschitz, coe_nnnorm]
  rw [drift_sub]
  exact (driftLinear ν).le_opNorm (z-w)

lemma lipschitzWith_diffusionFamily :
    LipschitzWith (diffusionLipschitz (n := n)) (diffusionFamily (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [diffusionFamily_eq_affine, dist_add_right]
  exact (diffusionLinear (n := n)).lipschitzWith.dist_le_mul z w

noncomputable def diffusion (z : n × n × Bool → ℝ) (c : n × n × Bool)
    (a : Bool × (n × n × Bool)) : ℝ := diffusionFamily z a c

lemma lipschitzWith_drift_coordinate (ν μ : ℝ) (c : n × n × Bool) :
    LipschitzWith (driftLipschitz (n := n) ν) (fun z => drift ν μ z c) := by
  simpa only [one_mul, Function.comp_def] using (LipschitzWith.eval c).comp (lipschitzWith_drift ν μ)

lemma lipschitzWith_diffusion_coordinate (c : n × n × Bool) (a : Bool × (n × n × Bool)) :
    LipschitzWith (diffusionLipschitz (n := n)) (fun z => diffusion z c a) := by
  simpa only [one_mul, Function.comp_def, diffusion] using
    (LipschitzWith.eval c).comp ((LipschitzWith.eval a).comp lipschitzWith_diffusionFamily)

noncomputable def driftGrowth (ν μ : ℝ) : ℝ≥0 := driftLipschitz (n := n) ν + ‖drift (n := n) ν μ 0‖₊
noncomputable def diffusionGrowth : ℝ≥0 := diffusionLipschitz (n := n) + ‖diffusionFamily (n := n) 0‖₊

lemma drift_growth (ν μ : ℝ) (z : n × n × Bool → ℝ) (c : n × n × Bool) :
    ‖drift ν μ z c‖ ≤ (driftGrowth (n := n) ν μ : ℝ) * (1 + ‖z‖) :=
  (norm_le_pi_norm (drift ν μ z) c).trans (growth_of_lipschitz _ _ (lipschitzWith_drift ν μ) z)

lemma diffusion_growth (z : n × n × Bool → ℝ) (c : n × n × Bool) (a : Bool × (n × n × Bool)) :
    ‖diffusion z c a‖ ≤ (diffusionGrowth (n := n) : ℝ) * (1 + ‖z‖) :=
  ((norm_le_pi_norm (diffusionFamily z a) c).trans (norm_le_pi_norm (diffusionFamily z) a)).trans
    (growth_of_lipschitz _ _ lipschitzWith_diffusionFamily z)

lemma sourceDrift_isHermitian (ν μ : ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (sourceDrift ν μ H).IsHermitian := by
  show (sourceDrift ν μ H)ᴴ = sourceDrift ν μ H
  simp only [sourceDrift, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, hH.eq, Matrix.conjTranspose_one]

lemma sourceDiffusion_isHermitian (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (a : Bool × (n × n × Bool)) : (sourceDiffusion H a).IsHermitian := by
  rcases a with ⟨b,j⟩
  cases b
  · exact hermitianDirection_isHermitian j
  · show (sourceDiffusion H (true,j))ᴴ = sourceDiffusion H (true,j)
    simp [sourceDiffusion, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, hH.eq, add_comm]

lemma drift_eq_source (ν μ : ℝ) (z : n × n × Bool → ℝ)
    (hz : (matrixOfCoordinates z).IsHermitian) :
    drift ν μ z = coordinatesOfMatrix (sourceDrift ν μ (matrixOfCoordinates z)) := by
  rw [drift, projectedMatrix_eq_of_isHermitian z hz]

lemma diffusion_eq_source (z : n × n × Bool → ℝ) (hz : (matrixOfCoordinates z).IsHermitian)
    (c : n × n × Bool) (a : Bool × (n × n × Bool)) :
    diffusion z c a = coordinatesOfMatrix (sourceDiffusion (matrixOfCoordinates z) a) c := by
  change coordinatesOfMatrix (sourceDiffusion (projectedMatrix z) a) c = _
  rw [projectedMatrix_eq_of_isHermitian z hz]

lemma drift_isHermitian (ν μ : ℝ) (z : n × n × Bool → ℝ) :
    (matrixOfCoordinates (drift ν μ z)).IsHermitian := by
  rw [drift, matrixOfCoordinates_coordinatesOfMatrix]
  exact sourceDrift_isHermitian ν μ _ (hermitianProjection_isHermitian _)

lemma diffusion_isHermitian (z : n × n × Bool → ℝ) (a : Bool × (n × n × Bool)) :
    (matrixOfCoordinates (fun c => diffusion z c a)).IsHermitian := by
  change (matrixOfCoordinates (coordinatesOfMatrix _)).IsHermitian
  rw [matrixOfCoordinates_coordinatesOfMatrix]
  exact sourceDiffusion_isHermitian _ (hermitianProjection_isHermitian _) a

end MatrixBougerol.UnsquaredCoordinateLipschitz
