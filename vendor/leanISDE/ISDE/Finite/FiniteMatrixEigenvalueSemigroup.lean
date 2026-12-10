import ISDE.Finite.MatrixAffineMarkov
import ISDE.Finite.MatrixSpectralSemigroup
import ISDE.Finite.MatrixUnitaryLaw

/-! The Feller semigroup of the ordered eigenvalues of the actual
Hermitian matrix diffusion, on the closed nonnegative chamber. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal CauchyMoments

variable {N : ℕ}

/-- The actual matrix kernels are equivariant for every deterministic unitary. -/
theorem matrixMarkovSemigroup_unitary (η : ℝ) (t : ℝ≥0)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (H : PositiveHermitian N) :
    (matrixMarkovSemigroup η N).kernel t (positiveHermitianConjugate U H) =
      ((matrixMarkovSemigroup η N).kernel t H).map (positiveHermitianConjugate U) := by
  let B := faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))
  let D := matrixNaturalBrownianBasis N
  let P := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
  let J := positiveHermitianConjugate U H
  obtain ⟨X⟩ := exists_matrixSDESolution D η H.val
  obtain ⟨Y⟩ := exists_matrixSDESolution D η J.val
  let Q := matrixMarkovSemigroup η N
  have hm (u : MatrixDriverIndex N) (s : ℝ≥0) :
      Measurable (B.B u s) := ((B.adapted u s).mono (B.filtration.le s)).measurable
  have hpath := faithfulFilteredBrownianBasis_independent_paths (Fintype.card (MatrixDriver N))
  have hLaw := MatrixSDESolution.unitary_identDistrib_natural B.B B.brownian hm hpath U X Y
  have hterm :
      P.map (fun w => hermitianConjugate U (X.matrix t w)) = P.map (Y.matrix t) :=
    (hLaw.comp (measurable_pi_apply t)).map_eq
  let v : PositiveHermitian N → Hermitian N := Subtype.val
  have hv : MeasurableEmbedding v :=
    (isClosed_positiveHermitian (N := N)).isClosedEmbedding_subtypeVal.measurableEmbedding
  have hC : Measurable (hermitianConjugate U : Hermitian N → Hermitian N) :=
    (hermitianConjugationContinuousEquiv U).continuous.measurable
  have hX : Measurable (X.matrix t) :=
    ((matrixCoordinates N).symm.continuous.comp_stronglyMeasurable
      ((X.adapted t).mono (D.filtration.le t))).measurable
  apply hv.map_injective
  change (Q.kernel t J).map v = ((Q.kernel t H).map (positiveHermitianConjugate U)).map v
  calc
    _ = P.map (Y.matrix t) := matrixMarkovSemigroup_eq_terminal η J Y t
    _ = P.map (fun w => hermitianConjugate U (X.matrix t w)) := hterm.symm
    _ = ((Q.kernel t H).map v).map (hermitianConjugate U) := by
      rw [matrixMarkovSemigroup_eq_terminal η H X t, Measure.map_map hC hX]
      rfl
    _ = _ := by
      rw [Measure.map_map hC hv.measurable,
        Measure.map_map hv.measurable (continuous_positiveHermitianConjugate U).measurable]
      rfl

/-- Ordered eigenvalues of the finite (74) diffusion have this canonical
Markov semigroup, including all starts in the closed chamber. -/
noncomputable def finiteMatrixEigenvalueSemigroup (η : ℝ) (N : ℕ) : MarkovSemigroup (WFin N) :=
  spectralMatrixSemigroup (matrixMarkovSemigroup η N) (matrixMarkovSemigroup_unitary η)

theorem isFeller_finiteMatrixEigenvalueSemigroup (η : ℝ) (N : ℕ) :
    IsFeller (finiteMatrixEigenvalueSemigroup η N) :=
  isFeller_spectralMatrixSemigroup (matrixMarkovSemigroup η N) (isFeller_matrixMarkovSemigroup η N)
    (matrixMarkovSemigroup_unitary η)

/-- Weak continuity of the actual spectral transition law on the closed chamber. -/
theorem continuous_finiteMatrixEigenvalueSemigroup_kernel (η : ℝ) (N : ℕ) (t : ℝ≥0) :
    letI := (finiteMatrixEigenvalueSemigroup η N).markov t
    Continuous (fun x => ((finiteMatrixEigenvalueSemigroup η N).kernel t x).toProbabilityMeasure) := by
  let Q := matrixMarkovSemigroup η N
  let J := finiteMatrixEigenvalueSemigroup η N
  letI := Q.markov t
  letI := J.markov t
  have h (x : WFin N) : (J.kernel t x).toProbabilityMeasure =
      ((Q.kernel t (positiveHermitianDiagonal x)).toProbabilityMeasure).map positiveHermitianEigenvalues := by
    apply Subtype.ext
    change spectralMatrixKernel (Q.kernel t) x = _
    exact spectralMatrixKernel_apply (Q.kernel t) x
  change Continuous (fun x => (J.kernel t x).toProbabilityMeasure)
  simp_rw [h]
  exact (ProbabilityMeasure.continuous_map continuous_positiveHermitianEigenvalues).comp
    ((continuous_matrixMarkovSemigroup_kernel η N t).comp continuous_positiveHermitianDiagonal)

/-- Its fixed-time laws are those of the ordered spectrum from any actual
nonnegative matrix start with the specified initial eigenvalues. -/
theorem finiteMatrixEigenvalueSemigroup_eq_terminal (η : ℝ) (H : PositiveHermitian N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η H.val) (t : ℝ≥0) :
    ((finiteMatrixEigenvalueSemigroup η N).kernel t (positiveHermitianEigenvalues H)).map
        (Subtype.val : WFin N → Fin N → ℝ) =
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))).map
        (fun w => orderedHermitianEigenvalues (X.matrix t w)) := by
  let v : PositiveHermitian N → Hermitian N := Subtype.val
  let Q := matrixMarkovSemigroup η N
  let e : Hermitian N → (Fin N → ℝ) := orderedHermitianEigenvalues
  have hX : Measurable (X.matrix t) :=
    ((matrixCoordinates N).symm.continuous.comp_stronglyMeasurable
      ((X.adapted t).mono ((matrixNaturalBrownianBasis N).filtration.le t))).measurable
  change (spectralMatrixKernel (Q.kernel t) (positiveHermitianEigenvalues H)).map Subtype.val = _
  rw [spectralMatrixKernel_apply_of_equivariant (Q.kernel t) (matrixMarkovSemigroup_unitary η t)]
  change ((Q.kernel t H).map positiveHermitianEigenvalues).map Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe continuous_positiveHermitianEigenvalues.measurable]
  change (Q.kernel t H).map (e ∘ v) = _
  rw [← Measure.map_map continuous_orderedHermitianEigenvalues.measurable measurable_subtype_coe,
    matrixMarkovSemigroup_eq_terminal η H X t, Measure.map_map continuous_orderedHermitianEigenvalues.measurable hX]
  rfl

end ISDE.Finite
