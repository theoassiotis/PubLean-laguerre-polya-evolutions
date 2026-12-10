module

public import GLNSpde.Finite.MatrixGLInitialAction
public import GLNSpde.Finite.MatrixGLSpectral
public import OV.HermitianSpectrum
public import Mathlib.Analysis.Matrix.PosDef

/-! Checked sorted Gram spectra and their actual continuous path map.
The reused ordered spectral continuity theorem retains all multiplicities,
so the initial-data continuity results include tied and singular starts. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology ComplexOrder

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The actual left Gram matrix as a Hermitian matrix in the reused source. -/
noncomputable def glMatrix_hermitianGram {n : ℕ} (M : ComplexMatrix n) : OV.MatrixModel.Hermitian n :=
  ⟨glLeftGram M, glLeftGram_isHermitian M⟩

/-- Nonnegativity of every ordered left-Gram eigenvalue, including zero ones. -/
theorem glMatrix_orderedGram_nonneg {n : ℕ} (M : ComplexMatrix n) (i : Fin n) :
    0 ≤ (OV.MatrixModel.eigenvalues (glMatrix_hermitianGram M)).x i := by
  obtain ⟨j, hj⟩ := OV.MatrixModel.exists_library_eigenvalue (glMatrix_hermitianGram M) i
  rw [hj]
  exact (Matrix.posSemidef_self_mul_conjTranspose M).eigenvalues_nonneg j

 
noncomputable def glMatrix_sortedGram {n : ℕ} (M : ComplexMatrix n) : WPlus n :=
  ⟨(OV.MatrixModel.eigenvalues (glMatrix_hermitianGram M)).x,
    (OV.MatrixModel.eigenvalues (glMatrix_hermitianGram M)).ordered,
    glMatrix_orderedGram_nonneg M⟩

/-- Ordered spectral continuity is imported with all collision cases retained. -/
theorem continuous_glMatrix_sortedGram {n : ℕ} : Continuous (glMatrix_sortedGram (n := n)) := by
  apply Continuous.subtype_mk
  apply OV.Tuple.continuous_x.comp
  apply (OV.MatrixModel.continuous_eigenvalues n).comp
  apply Continuous.subtype_mk
  unfold glLeftGram
  fun_prop

/-- The sorted left spectrum realizes the receiving right-Gram definition. -/
theorem glMatrix_sortedGram_spec {n : ℕ} (M : ComplexMatrix n) :
    squaredSingularValues M (glMatrix_sortedGram M) := by
  rw [squaredSingularValues_iff_leftGram]
  exact OV.MatrixModel.charpoly_eq (glMatrix_hermitianGram M)

/-- Invertible matrices have strictly positive squared singular values;
no distinctness of those singular values is asserted. -/
theorem glMatrix_sortedGram_pos {n : ℕ} (M : ComplexMatrix n) (hM : IsUnit M) (i : Fin n) :
    0 < (glMatrix_sortedGram M).1 i := by
  obtain ⟨j, hj⟩ := OV.MatrixModel.exists_library_eigenvalue (glMatrix_hermitianGram M) i
  change 0 < (OV.MatrixModel.eigenvalues (glMatrix_hermitianGram M)).x i
  rw [hj]
  exact (Matrix.PosDef.mul_conjTranspose_self M (Matrix.vecMul_injective_iff_isUnit.mpr hM)).eigenvalues_pos j

/-- The finite edge scaling of the singular-value path, exactly as (6)–(7),
without the additional rank division used later in the enhanced embedding. -/
noncomputable def glMatrix_edgeSpectrumPath {n : ℕ} (p : Path (ComplexMatrix n)) : Path (WPlus n) where
  toFun t := ⟨fun i => Real.exp (-(n : ℝ)*(t : ℝ)/2) * (glMatrix_sortedGram (p (t/4))).1 i,
    (glMatrix_sortedGram (p (t/4))).2.1.const_mul (Real.exp_nonneg _),
    fun i => mul_nonneg (Real.exp_nonneg _) ((glMatrix_sortedGram (p (t/4))).2.2 i)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hv : Continuous (fun t : Time => (glMatrix_sortedGram (p (t/4))).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_glMatrix_sortedGram.comp (p.continuous.comp (continuous_id.div_const 4))))
    exact (Real.continuous_exp.comp (by fun_prop)).mul hv

@[simp] theorem glMatrix_edgeSpectrumPath_apply {n : ℕ} (p : Path (ComplexMatrix n)) (t : Time) (i : Fin n) :
    (glMatrix_edgeSpectrumPath p t).1 i =
      Real.exp (-(n : ℝ)*(t : ℝ)/2) * (glMatrix_sortedGram (p (t/4))).1 i := rfl

/-- The normalized spectral observation is continuous in the original
compact-open path topologies, even at collisions and singular matrices. -/
theorem continuous_glMatrix_edgeSpectrumPath {n : ℕ} :
    Continuous (glMatrix_edgeSpectrumPath (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have he : Continuous (fun q : Path (ComplexMatrix n) × Time => q.1 (q.2/4)) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.div_const 4))
  have hv : Continuous (fun q : Path (ComplexMatrix n) × Time =>
      (glMatrix_sortedGram (q.1 (q.2/4))).1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_glMatrix_sortedGram.comp he))
  exact (Real.continuous_exp.comp (by fun_prop)).mul hv

 
theorem glMatrix_edgeSpectrumPath_graph {n : ℕ} (p : Path (ComplexMatrix n)) :
    ∀ t : Time, ∃ x : WPlus n, squaredSingularValues (p (t/4)) x ∧
      ∀ i, (glMatrix_edgeSpectrumPath p t).1 i = Real.exp (-(n : ℝ)*(t : ℝ)/2)*x.1 i := by
  intro t
  exact ⟨glMatrix_sortedGram (p (t/4)), glMatrix_sortedGram_spec _, fun _ => rfl⟩

/-- Every matrix path law has the exact required normalized spectral graph
law, independently of any particle SDE identification. -/
theorem glMatrix_edgeSpectrum_graphLaw {n : ℕ} (μ : PathLaw (ComplexMatrix n)) :
    graphLaw (fun p q => ∀ t : Time, ∃ x : WPlus n, squaredSingularValues (p (t/4)) x ∧
      ∀ i, (q t).1 i = Real.exp (-(n : ℝ)*(t : ℝ)/2)*x.1 i)
      μ (μ.map glMatrix_edgeSpectrumPath) :=
  ⟨glMatrix_edgeSpectrumPath, continuous_glMatrix_edgeSpectrumPath.measurable,
    Eventually.of_forall glMatrix_edgeSpectrumPath_graph, rfl⟩

/-- The common normalized particle path laws are weakly continuous in every
initial matrix, including tied positive spectra and singular starts. -/
theorem continuous_glMatrix_edgeSpectrum_laws {n : ℕ} (μ : PathLaw (ComplexMatrix n)) :
    Continuous (fun A : ComplexMatrix n =>
      (μ.map (glMatrix_leftMulPath A)).map glMatrix_edgeSpectrumPath) :=
  (ProbabilityMeasure.continuous_map continuous_glMatrix_edgeSpectrumPath).comp
    (continuous_glMatrix_leftMul_laws μ)

end GLNSpde
