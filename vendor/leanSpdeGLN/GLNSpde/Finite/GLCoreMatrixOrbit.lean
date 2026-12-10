import GLNSpde.Finite.GLCoreMatrixMoments
import GLNSpde.Finite.GLCoreMatrixSpectrum
import GLNSpde.Boundary.PositiveGLISDEMarkov
import ISDE.Finite.MatrixInvariantTests

/-! The spectral orbit of the GL finite semigroup comes from the same
Hermitian affine expectation machinery as ISDE Proposition 3.7, with
the actual GL multiplier and a zero offset. -/

noncomputable section

open Filter Matrix Set MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal Topology ZeroAtInfty

namespace GLNSpde
open Draft ISDE.Finite
open CauchyMoments (hermitianConjugate hermitianDiagonal)

variable {n : ℕ}

/-- The fixed-time parameter distribution of the GL positive-cone action. -/
def glCoreMatrixParameterLaw (μ : PathLaw (Draft.ComplexMatrix n)) (t : Time) :
    Measure (PositiveMatrixAffineParameters n) :=
  (μ : Measure _).map (glCoreMatrixParameters t)

instance glCoreMatrixParameterLaw_isProbability (μ : PathLaw (Draft.ComplexMatrix n)) (t : Time) :
    IsProbabilityMeasure (glCoreMatrixParameterLaw μ t) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_glCoreMatrixParameters t).measurable.aemeasurable).2 inferInstance

theorem integrable_glCoreMatrixParameterLaw_norm_dyadicPow
    {θ : ℝ} {μ : PathLaw (Draft.ComplexMatrix n)} (h0 : startsAt μ 1)
    (hμ : solvesGLMatrix θ μ) (k : ℕ) (t : Time) :
    Integrable (fun q => ‖q.1‖ ^ (2^(k+1))) (glCoreMatrixParameterLaw μ t) := by
  let c := Real.exp (-(n : ℝ)*(t : ℝ)/4)
  apply (integrable_map_measure ((continuous_norm.comp continuous_fst).pow _).aestronglyMeasurable
    (continuous_glCoreMatrixParameters t).measurable.aemeasurable).2
  have hi := (integrable_glMatrixLaw_norm_dyadicPow h0 hμ k (t/4)).const_mul (‖c‖ ^ (2^(k+1)))
  convert hi using 1
  funext p
  change ‖c • (p (t/4))ᴴ‖ ^ (2^(k+1)) = _
  rw [norm_smul, ← Matrix.star_eq_conjTranspose, norm_star, mul_pow]

private theorem ae_glCoreMatrixParameters_isUnit
    {θ : ℝ} {μ : PathLaw (Draft.ComplexMatrix n)} (hμ : solvesGLMatrix θ μ) (t : Time) :
    ∀ᵐ p ∂(μ : Measure (Path (Draft.ComplexMatrix n))), IsUnit (glCoreMatrixParameters t p).1 := by
  rcases hμ with ⟨Ω, m, P, F, Y, B, hY, hmap, _, _, hunit, _⟩
  have hS : MeasurableSet {p : Path (Draft.ComplexMatrix n) | IsUnit (p (t/4))} := by
    have he (p : Path (Draft.ComplexMatrix n)) :
        IsUnit (p (t/4)) ↔ (p (t/4)).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
    simp only [he]
    exact (isClosed_eq (continuous_id.matrix_det.comp (continuous_eval_const (t/4)))
      continuous_const).measurableSet.compl
  have hp : ∀ᵐ p ∂(μ : Measure (Path (Draft.ComplexMatrix n))), IsUnit (p (t/4)) := by
    rw [← hmap, ae_map_iff hY.aemeasurable hS]
    exact hunit.mono fun ω hw => hw (t/4)
  filter_upwards [hp] with p hp
  let c := Real.exp (-(n : ℝ)*(t : ℝ)/4)
  have hc : IsUnit c := isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne'
  change IsUnit (c • (p (t/4))ᴴ)
  rw [← Units.smul_isUnit hc, isUnit_smul_iff, ← Matrix.star_eq_conjTranspose]
  exact hp.star

/-- The actual GL matrix congruence sends positive-cone C₀ tests to C₀.
Each sampled congruence is proper almost surely. -/
theorem glCoreMatrixKernel_preservesC0
    {θ : ℝ} {μ : PathLaw (Draft.ComplexMatrix n)} (hμ : solvesGLMatrix θ μ) (t : Time) :
    ISDE.PreservesC0 (positiveMatrixAffineKernel (glCoreMatrixParameterLaw μ t)) := by
  let Φ (p : Path (Draft.ComplexMatrix n)) (H : PositiveHermitian n) :=
    matrixAffineEvaluate (H, glCoreMatrixParameters t p)
  have hΦ (H : PositiveHermitian n) : Measurable (fun p => Φ p H) :=
    (continuous_matrixAffineEvaluate.comp
      (continuous_const.prodMk (continuous_glCoreMatrixParameters t))).measurable
  refine preservesC0_of_proper_matrix_laws (P := (μ : Measure (Path (Draft.ComplexMatrix n))))
    _ Φ (fun H => (hΦ H).aemeasurable) ?_ ?_
  · intro H
    have hM : Measurable (fun q : PositiveMatrixAffineParameters n => matrixAffineEvaluate (H, q)) :=
      (continuous_matrixAffineEvaluate.comp (continuous_const.prodMk continuous_id)).measurable
    rw [positiveMatrixAffineKernel_apply, glCoreMatrixParameterLaw,
      Measure.map_map hM (continuous_glCoreMatrixParameters t).measurable]
    try rfl
  · filter_upwards [ae_glCoreMatrixParameters_isUnit hμ t] with p hp
    exact isProperMap_positiveHermitianAffine _ hp _

/-- The ambient orbit restricted to any permutation of the closed diagonal
is exactly the GL Feller orbit of the corresponding invariant test. -/
theorem glCoreMatrixAmbientOrbit_eq_operator (θ : ℝ) {k : ℕ}
    {μ : PathLaw (Draft.ComplexMatrix (k+1))} (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (t : Time) (f : Hermitian (k+1) → ℝ) (hf : Continuous f) (hfK : HasCompactSupport f)
    (hfI : ∀ (U : Matrix.unitaryGroup (Fin (k+1)) ℂ) H, f (hermitianConjugate U H) = f H)
    (σ : Equiv.Perm (Fin (k+1))) (x : WPlus (k+1)) :
    matrixAffineAmbientOrbit (glCoreMatrixParameterLaw μ t) f (glCorePermutedDiagonal σ x).val =
      (glFiniteISDESemigroup_isFeller θ k).operator t (invariantDiagonalTestC0 f hf hfK) x := by
  let H := glCorePermutedDiagonal σ x
  let a := invariantDiagonalTestC0 f hf hfK
  have ha (Y : PositiveHermitian (k+1)) : f Y.val = a (positiveHermitianEigenvalues Y) := by
    obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal Y.val
    change f Y.val = f (hermitianDiagonal (orderedHermitianEigenvalues Y.val))
    rw [← hU, hfI]
  have hq : Measurable (fun p : Path (Draft.ComplexMatrix (k+1)) =>
      matrixAffineEvaluate (H, glCoreMatrixParameters t p)) :=
    (continuous_matrixAffineEvaluate.comp
      (continuous_const.prodMk (continuous_glCoreMatrixParameters t))).measurable
  have hM : Measurable (fun q : PositiveMatrixAffineParameters (k+1) => matrixAffineEvaluate (H, q)) :=
    (continuous_matrixAffineEvaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hcom : Measurable (fun p : Path (Draft.ComplexMatrix (k+1)) =>
      positiveHermitianEigenvalues (matrixAffineEvaluate (H, glCoreMatrixParameters t p))) :=
    continuous_positiveHermitianEigenvalues.measurable.comp hq
  rw [matrixAffineAmbientOrbit_eq_integral_kernel _ f hf H, ISDE.IsFeller.operator_apply]
  change (∫ Y : PositiveHermitian (k+1),
      f Y.val ∂positiveMatrixAffineKernel (glCoreMatrixParameterLaw μ t) H) =
    ∫ y, a y ∂closedGLTransitionKernel θ t x
  rw [show (∫ y, a y ∂closedGLTransitionKernel θ t x) =
    closedGLTransitionAction θ t a.toBCF x from closedGLTransitionKernel_integral θ t a.toBCF x]
  change _ = ∫ p : Path (WPlus (k+1)), a (p t) ∂(closedGLFiniteLaw θ x : Measure _)
  rw [positiveMatrixAffineKernel_apply, glCoreMatrixParameterLaw,
    Measure.map_map hM (continuous_glCoreMatrixParameters t).measurable]
  change (∫ Y, (f ∘ Subtype.val) Y ∂((μ : Measure _).map
    (fun p => matrixAffineEvaluate (H, glCoreMatrixParameters t p)))) = _
  rw [integral_map hq.aemeasurable (hf.measurable.comp measurable_subtype_coe).aestronglyMeasurable]
  have hR := integral_map (ContinuousMap.measurable_eval t).aemeasurable
    (f := fun y : WPlus (k+1) => a y) a.continuous.measurable.aestronglyMeasurable
    (μ := (closedGLFiniteLaw θ x : Measure _))
  rw [← hR, ← glCoreMatrixSpectrum_map θ h0 hμ t σ x]
  change _ = ∫ y : WPlus (k+1), a y ∂((μ : Measure _).map
    (fun p => positiveHermitianEigenvalues (matrixAffineEvaluate (H, glCoreMatrixParameters t p))))
  symm
  calc
    _ = ∫ p, a (positiveHermitianEigenvalues (matrixAffineEvaluate (H, glCoreMatrixParameters t p)))
        ∂(μ : Measure (Path (Draft.ComplexMatrix (k+1)))) :=
      integral_map hcom.aemeasurable (f := fun y : WPlus (k+1) => a y)
        ((a.continuous.measurable : Measurable (fun y : WPlus (k+1) => a y)).aestronglyMeasurable)
    _ = _ := integral_congr_ae (Eventually.of_forall fun _ => (ha _).symm)

end GLNSpde
