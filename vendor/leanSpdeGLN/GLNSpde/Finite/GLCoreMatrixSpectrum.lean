import GLNSpde.Finite.MatrixGLSpectralClosedIdentification
import ISDE.Finite.MatrixAffineParameterLaw
import Mathlib.Tactic.Ring

/-! The finite GL transition as an ordered Hermitian congruence, with
arbitrary coordinate permutations of the deterministic diagonal start. -/

noncomputable section

open Filter Matrix Set MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder NNReal Topology

namespace GLNSpde
open Draft ISDE.Finite
open CauchyMoments (hermitianDiagonal hermitianConjugate hermitianConjugate_coe)

variable {n : ℕ}

private def glPermutedSqrt (σ : Equiv.Perm (Fin n)) (x : WPlus n) : Draft.ComplexMatrix n :=
  Matrix.diagonal fun i => (Real.sqrt (x.val (σ i)) : ℂ)

private theorem continuous_glPermutedSqrt (σ : Equiv.Perm (Fin n)) :
    Continuous (glPermutedSqrt σ) := by
  apply Continuous.matrix_diagonal
  exact continuous_pi fun i => Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp ((continuous_apply (σ i)).comp continuous_subtype_val))

private theorem glPermutedSqrt_gram (σ : Equiv.Perm (Fin n)) (x : WPlus n) :
    (glPermutedSqrt σ x)ᴴ * glPermutedSqrt σ x = (hermitianDiagonal (x.val ∘ σ)).val := by
  simp only [glPermutedSqrt, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext i
  change star (Real.sqrt (x.val (σ i)) : ℂ) * (Real.sqrt (x.val (σ i)) : ℂ) = (x.val (σ i) : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (x.property.2 (σ i))]

private theorem glPermutedSqrt_sortedGram (σ : Equiv.Perm (Fin n)) (x : WPlus n) :
    glMatrix_sortedGram (glPermutedSqrt σ x) = x := by
  apply squaredSingularValues_unique (glPermutedSqrt σ x) _ _ (glMatrix_sortedGram_spec _)
  unfold squaredSingularValues
  rw [glPermutedSqrt_gram]
  change (Matrix.diagonal (fun i => (x.val (σ i) : ℂ))).charpoly = _
  rw [Matrix.charpoly_diagonal]
  exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (x.val i : ℂ))

private theorem glMatrix_edgeSpectrumLaw_permutedStart (θ : ℝ)
    {μ : PathLaw (Draft.ComplexMatrix n)} (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (σ : Equiv.Perm (Fin n)) (x : WPlus n) :
    (μ.map (glMatrix_leftMulPath (glPermutedSqrt σ x))).map glMatrix_edgeSpectrumPath =
      closedGLFiniteLaw θ x := by
  have hstrict (y : StrictWPlus n) :
      (μ.map (glMatrix_leftMulPath (glPermutedSqrt σ y.val))).map glMatrix_edgeSpectrumPath =
        closedGLFiniteLaw θ y.val := by
    let A := glPermutedSqrt σ y.val
    have hA : IsUnit A := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i => by
      apply isUnit_iff_ne_zero.mpr
      exact_mod_cast (Real.sqrt_pos.mpr (y.property.2 (σ i))).ne'))
    rw [glMatrix_edgeSpectrumLaw_eq_closed θ A hA
      (by simpa only [Matrix.mul_one] using startsAt_glMatrix_leftMul A 1 h0)
      (solvesGLMatrix_leftMul A hA hμ), glPermutedSqrt_sortedGram]
  refine tendsto_nhds_unique (((continuous_glMatrix_edgeSpectrum_laws μ).comp
    (continuous_glPermutedSqrt σ)).continuousAt.tendsto.comp (strictWPlusApprox_tendsto x)) ?_
  exact ((continuous_closedGLFiniteLaw θ n).continuousAt.tendsto.comp
    (strictWPlusApprox_tendsto x)).congr (fun k => (hstrict (strictWPlusApprox x k)).symm)

private theorem orderedHermitianEigenvalues_smul_nonneg
    (c : ℝ) (hc : 0 ≤ c) (H : Hermitian n) :
    orderedHermitianEigenvalues (c • H) = c • orderedHermitianEigenvalues H := by
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  have hcomm : hermitianConjugate U (c • H) = c • hermitianConjugate U H := by
    apply Subtype.ext
    rw [hermitianConjugate_coe, show ((c • H : Hermitian n).val) = c • H.val from rfl]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hd : c • hermitianDiagonal (orderedHermitianEigenvalues H) =
      hermitianDiagonal (c • orderedHermitianEigenvalues H) := by
    apply Subtype.ext
    change c • Matrix.diagonal _ = Matrix.diagonal _
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [← orderedHermitianEigenvalues_conjugate U (c • H), hcomm, hU, hd]
  exact orderedHermitianEigenvalues_diagonal _ ((antitone_orderedHermitianEigenvalues H).const_mul hc)

private def glRightGramPositive (M : Draft.ComplexMatrix n) : PositiveHermitian n :=
  let h := Matrix.posSemidef_conjTranspose_mul_self M
  ⟨⟨Mᴴ * M, h.isHermitian.isSelfAdjoint⟩, h⟩

private theorem glRightGramPositive_sorted (M : Draft.ComplexMatrix n) :
    positiveHermitianEigenvalues (glRightGramPositive M) = glMatrix_sortedGram M := by
  symm
  apply squaredSingularValues_unique M _ _ (glMatrix_sortedGram_spec M)
  unfold squaredSingularValues
  let H : OV.MatrixModel.Hermitian n :=
    ⟨Mᴴ * M, (glRightGramPositive M).property.isHermitian⟩
  exact OV.MatrixModel.charpoly_eq H

/-- The multiplier for the edge-normalized Hermitian congruence. Its square
absorbs the deterministic exponential and its sample time is exactly t/4. -/
def glCoreMatrixParameters (t : Time) (p : Path (Draft.ComplexMatrix n)) :
    PositiveMatrixAffineParameters n :=
  (Real.exp (-(n : ℝ)*(t : ℝ)/4) • (p (t/4))ᴴ, zeroPositiveHermitian n)

theorem continuous_glCoreMatrixParameters (t : Time) :
    Continuous (glCoreMatrixParameters (n := n) t) := by
  have h : Continuous (fun p : Path (Draft.ComplexMatrix n) => (p (t/4))ᴴ) :=
    (continuous_eval_const (t/4)).matrix_conjTranspose
  have hc : Continuous (fun _ : Path (Draft.ComplexMatrix n) => Real.exp (-(n : ℝ)*(t : ℝ)/4)) :=
    continuous_const
  exact (hc.smul h).prodMk (continuous_const (y := zeroPositiveHermitian n))

/-- The closed positive input obtained by permuting the initial diagonal. -/
def glCorePermutedDiagonal (σ : Equiv.Perm (Fin n)) (x : WPlus n) : PositiveHermitian n :=
  ⟨hermitianDiagonal (x.val ∘ σ), (posSemidef_hermitianDiagonal_iff _).mpr
    (fun i => x.property.2 (σ i))⟩

private theorem glCoreMatrixSpectrum_pointwise (t : Time) (σ : Equiv.Perm (Fin n))
    (x : WPlus n) (p : Path (Draft.ComplexMatrix n)) :
    positiveHermitianEigenvalues
        (matrixAffineEvaluate (glCorePermutedDiagonal σ x, glCoreMatrixParameters t p)) =
      glMatrix_edgeSpectrumPath (glMatrix_leftMulPath (glPermutedSqrt σ x) p) t := by
  let M := p (t/4)
  let A := glPermutedSqrt σ x
  let c := Real.exp (-(n : ℝ)*(t : ℝ)/4)
  let b := Real.exp (-(n : ℝ)*(t : ℝ)/2)
  let Y := matrixAffineEvaluate (glCorePermutedDiagonal σ x, glCoreMatrixParameters t p)
  have hcb : c*c = b := by
    dsimp [c,b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hY : Y.val = b • (glRightGramPositive (A * M)).val := by
    apply Subtype.ext
    change ((positiveHermitianAffine (c • Mᴴ) (zeroPositiveHermitian n)
      (glCorePermutedDiagonal σ x)).val : Draft.ComplexMatrix n) = b • ((A*M)ᴴ * (A*M))
    rw [positiveHermitianAffine_coe, show ((zeroPositiveHermitian n).val : Draft.ComplexMatrix n) = 0 from rfl,
      add_zero]
    change (c • Mᴴ) * (hermitianDiagonal (x.val ∘ σ)).val * (c • Mᴴ)ᴴ = _
    rw [← glPermutedSqrt_gram σ x]
    change (c • Mᴴ) * (Aᴴ * A) * (c • Mᴴ)ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcb,
      Matrix.conjTranspose_mul]
    congr 1
    noncomm_ring
  apply Subtype.ext
  change orderedHermitianEigenvalues Y.val = _
  rw [hY, orderedHermitianEigenvalues_smul_nonneg b (Real.exp_nonneg _)]
  change b • (positiveHermitianEigenvalues (glRightGramPositive (A*M))).val = _
  rw [glRightGramPositive_sorted]
  rfl

/-- The sampled affine formula with zero offset gives exactly the
one-time GL transition law, also for permuted starts and zero eigenvalues. -/
theorem glCoreMatrixSpectrum_map (θ : ℝ) {μ : PathLaw (Draft.ComplexMatrix n)}
    (h0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (t : Time) (σ : Equiv.Perm (Fin n)) (x : WPlus n) :
    (μ : Measure _).map (fun p => positiveHermitianEigenvalues
      (matrixAffineEvaluate (glCorePermutedDiagonal σ x, glCoreMatrixParameters t p))) =
      (closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map (fun p => p t) := by
  simp_rw [glCoreMatrixSpectrum_pointwise]
  rw [← glMatrix_edgeSpectrumLaw_permutedStart θ h0 hμ σ x]
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (ContinuousMap.measurable_eval t) continuous_glMatrix_edgeSpectrumPath.measurable,
    Measure.map_map ((ContinuousMap.measurable_eval t).comp continuous_glMatrix_edgeSpectrumPath.measurable)
      (continuous_glMatrix_leftMulPath_fixed _).measurable]
  rfl

end GLNSpde
