module

public import GLNSpde.Finite.MatrixGLCanonical
public import MatrixBougerol.MultiplicativePolynomialMoments

/-! Moments of the actual GL matrix law used to differentiate its finite
semigroup orbit in the initial Hermitian matrix. -/

@[expose] public section
noncomputable section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace GLNSpde
open Draft
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.JointSourceMatrices
open MatrixBougerol.Equation6CoordinateLipschitz (matrixLinear coordinatesLinear)

private noncomputable def glMatrixDiffusionLinear {n : ℕ} (a : MatrixDriver n) :
    (MatrixDriver n → ℝ) →L[ℝ] (MatrixDriver n → ℝ) :=
  coordinatesLinear.comp ((({
    toFun M := glMatrixDiffusion a M
    map_add' M N := Matrix.add_mul M N _
    map_smul' r M := Matrix.smul_mul r M _
  } : ComplexMatrix n →ₗ[ℝ] ComplexMatrix n).toContinuousLinearMap).comp matrixLinear)

private theorem matrixOfCoordinates_glMatrixDiffusionLinear {n : ℕ}
    (a : MatrixDriver n) (x : MatrixDriver n → ℝ) :
    matrixOfCoordinates (glMatrixDiffusionLinear a x) =
      glMatrixDiffusion a (matrixOfCoordinates x) := by
  change matrixOfCoordinates (coordinatesOfMatrix (glMatrixDiffusion a (matrixOfCoordinates x))) = _
  exact matrixOfCoordinates_coordinatesOfMatrix _

/-- The second and fourth moments, and all higher dyadic moments, of the
actual identity-start GL matrix law are finite at each finite time. -/
theorem integrable_glMatrixLaw_norm_dyadicPow {n : ℕ} {θ : ℝ}
    {μ : PathLaw (ComplexMatrix n)} (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (k : ℕ) (t : Time) :
    Integrable (fun p : Path (ComplexMatrix n) => ‖p t‖ ^ (2^(k+1))) (μ : Measure _) := by
  rcases hμ with ⟨Ω, m, P, F, Y, B, hY, hmap, hYa, hB, _, hMI⟩
  let : SecondCountableTopology (ComplexMatrix n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  let : TopologicalSpace.PseudoMetrizableSpace (ComplexMatrix n) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))
  let M : Process Ω (ComplexMatrix n) := fun s ω => Y ω s
  let W : MatrixDriver n → Time → Ω → ℝ := fun a s ω => B a ω s
  have hMa : StronglyAdapted F M := fun s => (hYa s).stronglyMeasurable
  have hMc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun s => M s ω) :=
    Eventually.of_forall fun ω => (Y ω).continuous
  have hM0 : M 0 =ᵐ[(P : Measure Ω)] fun _ => 1 := by
    change ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = 1
    have hP : ∀ᵐ p ∂(P : Measure Ω).map Y, p 0 = 1 := hmap.symm ▸ h0
    exact (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mp hP
  have hraw (i j : Fin n) (T : Time) : TendstoInMeasure (P : Measure Ω)
      (fun q => rawGLMatrixItoSum M W i j T q) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun s => (θ : ℂ) * M s ω i j) T) :=
    (hMI i j T).congr (fun q => Eventually.of_forall fun ω =>
      (rawGLMatrixItoSum_eq Y B i j T q ω).symm) EventuallyEq.rfl
  have he := rawGLMatrix_canonical W hB.2.2.1 F (isBrownianFamily_stronglyAdapted hB)
    (isBrownianFamily_increment_indep hB) M hMa hMc θ hraw
  have hmom := MatrixBougerol.MultiplicativePolynomialMoments.native_linear_uniform_dyadic_moments
    k W hB.2.2.1 F (isBrownianFamily_stronglyAdapted hB)
    (isBrownianFamily_increment_indep hB)
    (fun a b hab s u _ => isBrownianFamily_cross_increment_indep hB hab s u)
    (fun a b _ s u hsu => isBrownianFamily_joint_increment_indep hB a b s u hsu)
    glMatrixDiffusionLinear glMatrixDiffusion continuous_glMatrixDiffusion
    matrixOfCoordinates_glMatrixDiffusionLinear θ M hMa hMc hM0 (by
      intro r i j T
      have hsmul : (fun s ω => (θ : ℂ) • M s ω) = fun s ω => θ • M s ω := by
        funext s ω
        ext i j
        exact Complex.real_smul.symm
      have hh := he r i j T
      rw [hsmul] at hh
      exact hh)
  obtain ⟨_, ht⟩ := hmom t
  rw [← hmap]
  exact (integrable_map_measure ((continuous_eval_const t).norm.pow _).aestronglyMeasurable
    hY.aemeasurable).mpr (ht t le_rfl).1

end GLNSpde
