module

public import GLNSpde.Finite.MatrixGLSortedSpectrum

/-! Continuous canonical diagonal starts and normalized spectral path laws
on the entire closed nonnegative chamber. This constructs their coupling
and continuous extension, without asserting the remaining particle SDE or
Markov identification. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology ComplexOrder

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- A decreasing real-root tuple is determined by the squared-singular-value
characteristic polynomial, even at ties and zero coordinates. -/
theorem squaredSingularValues_unique {n : ℕ} (M : ComplexMatrix n) (x y : WPlus n)
    (hx : squaredSingularValues M x) (hy : squaredSingularValues M y) : x = y := by
  let tx : OV.Tuple n := ⟨x.1, x.2.1⟩
  let ty : OV.Tuple n := ⟨y.1, y.2.1⟩
  have hm (t : OV.Tuple n) : (OV.Orbital.rootPolynomial t).map (algebraMap ℝ ℂ) =
      ∏ i, (Polynomial.X - Polynomial.C (t.x i : ℂ)) := by
    simp [OV.Orbital.rootPolynomial, Polynomial.map_prod]
  have hr : OV.Orbital.rootPolynomial tx = OV.Orbital.rootPolynomial ty := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [hm, hm]
    exact hx.symm.trans hy
  have he := OV.Orbital.rootPolynomial_injective n hr
  exact Subtype.ext (congrArg OV.Tuple.x he)

/-- The canonical real diagonal square root of a closed nonnegative row. -/
noncomputable def glMatrix_diagonalStart {n : ℕ} (x : WPlus n) : ComplexMatrix n :=
  Matrix.diagonal fun i => (Real.sqrt (x.1 i) : ℂ)

/-- Initial matrix representatives depend continuously on the whole closed
chamber, including tied positive coordinates and zero eigenvalues. -/
theorem continuous_glMatrix_diagonalStart {n : ℕ} : Continuous (glMatrix_diagonalStart (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i = j
  · subst j
    simp only [glMatrix_diagonalStart, Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_apply i).comp continuous_subtype_val))
  · simp only [glMatrix_diagonalStart, Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

/-- The square-root representative has exactly the requested Gram matrix. -/
theorem glMatrix_diagonalStart_gram {n : ℕ} (x : WPlus n) :
    (glMatrix_diagonalStart x)ᴴ * glMatrix_diagonalStart x = Matrix.diagonal fun i => (x.1 i : ℂ) := by
  simp only [glMatrix_diagonalStart, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change star (Real.sqrt (x.1 i) : ℂ) * (Real.sqrt (x.1 i) : ℂ) = (x.1 i : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (x.2.2 i)]

/-- The canonical representative realizes the prescribed closed row. -/
theorem glMatrix_diagonalStart_spec {n : ℕ} (x : WPlus n) :
    squaredSingularValues (glMatrix_diagonalStart x) x := by
  unfold squaredSingularValues
  rw [glMatrix_diagonalStart_gram, Matrix.charpoly_diagonal]

/-- Sorted spectral observation recovers every canonical closed start. -/
@[simp] theorem glMatrix_sortedGram_diagonalStart {n : ℕ} (x : WPlus n) :
    glMatrix_sortedGram (glMatrix_diagonalStart x) = x :=
  squaredSingularValues_unique _ _ _ (glMatrix_sortedGram_spec _) (glMatrix_diagonalStart_spec x)

/-- Actual coupled normalized spectral path law for a fixed identity-start
matrix path law and any closed-chamber initial row. -/
noncomputable def glMatrix_closedParticleLaw {n : ℕ} (μ : PathLaw (ComplexMatrix n)) (x : WPlus n) :
    PathLaw (WPlus n) :=
  (μ.map (glMatrix_leftMulPath (glMatrix_diagonalStart x))).map glMatrix_edgeSpectrumPath

/-- Whole-path weak continuity of the coupled closed-chamber laws. -/
theorem continuous_glMatrix_closedParticleLaw {n : ℕ} (μ : PathLaw (ComplexMatrix n)) :
    Continuous (glMatrix_closedParticleLaw μ) :=
  (continuous_glMatrix_edgeSpectrum_laws μ).comp continuous_glMatrix_diagonalStart

/-- The spectral path observation retains the correct initial row. -/
theorem startsAt_glMatrix_edgeSpectrum {n : ℕ} {μ : PathLaw (ComplexMatrix n)}
    (A : ComplexMatrix n) (hμ : startsAt μ A) :
    startsAt (μ.map glMatrix_edgeSpectrumPath) (glMatrix_sortedGram A) := by
  change ∀ᵐ p ∂(μ : Measure (Path (ComplexMatrix n))).map glMatrix_edgeSpectrumPath,
    p 0 = glMatrix_sortedGram A
  rw [ae_map_iff continuous_glMatrix_edgeSpectrumPath.measurable.aemeasurable]
  · filter_upwards [hμ] with p hp
    apply Subtype.ext
    funext i
    simp [glMatrix_edgeSpectrumPath_apply, hp]
  · exact measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const

/-- The continuous closed-chamber coupling starts at the prescribed row,
including all singular starts. No weak particle SDE is claimed here. -/
theorem glMatrix_closedParticleLaw_startsAt {n : ℕ} {μ : PathLaw (ComplexMatrix n)}
    (hμ : startsAt μ 1) (x : WPlus n) : startsAt (glMatrix_closedParticleLaw μ x) x := by
  have hA : startsAt (μ.map (glMatrix_leftMulPath (glMatrix_diagonalStart x))) (glMatrix_diagonalStart x) := by
    simpa only [Matrix.mul_one] using startsAt_glMatrix_leftMul (glMatrix_diagonalStart x) 1 hμ
  simpa only [glMatrix_closedParticleLaw, glMatrix_sortedGram_diagonalStart] using
    startsAt_glMatrix_edgeSpectrum (glMatrix_diagonalStart x) hA

end GLNSpde
