import ISDE.Finite.MatrixAffineOrbitSmooth
import ISDE.Finite.MatrixUnitaryLaw
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Unitary equivariance of the affine orbit on the entire Hermitian space,
and the resulting permutation symmetry of its diagonal restriction. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianConjugate_coe hermitianDiagonal)
open LaguerreGeneral.Internal (faithfulBrownianMeasure faithfulFilteredBrownianBasis)
open MatrixBougerol.HermitianAffineExpectation (conjugation conjugation_coe continuous_conjugation)

variable {N : ℕ}

/-- The ambient extension is the actual SDE expectation from every Hermitian
initial state, including those outside the closed positive cone. -/
theorem matrixCanonicalAffineAmbientOrbit_eq_terminal (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Measurable f) (H : Hermitian N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η H) :
    matrixCanonicalAffineAmbientOrbit η t f H =
      ∫ w, f (X.matrix t w) ∂(faithfulBrownianMeasure (Fintype.card (MatrixDriver N))) := by
  let S := matrixCanonicalMultiplicative η N
  let g (q : PositiveMatrixAffineParameters N) := conjugation N q.1 (H + q.2.val)
  have hg : Continuous g :=
    ((continuous_conjugation N).comp continuous_fst).clm_apply
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))
  have hfq : Measurable (fun q => f (g q)) := hf.comp hg.measurable
  change (∫ q, f (g q) ∂((faithfulBrownianMeasure (Fintype.card (MatrixDriver N))).map
    (S.affineParameters t))) = _
  rw [integral_map (S.measurable_affineParameters t).aemeasurable
    hfq.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [S.affineParameters_exact, S.inverse_eq_inv,
    matrixSDESolution_eq_affineRepresentation X S] with w hw hInv hX
  congr 1
  apply Subtype.ext
  change (conjugation N (S.affineParameters t w).1
    (H + (S.affineParameters t w).2.val) : ComplexMatrix N) = (X.matrix t w : ComplexMatrix N)
  rw [conjugation_coe, hX t]
  change (S.affineParameters t w).1 *
    ((H : ComplexMatrix N) + ((S.affineParameters t w).2.val : ComplexMatrix N)) *
      (S.affineParameters t w).1ᴴ = _
  rw [(hw t).1, (hw t).2, (hInv t).2]
  rfl

/-- Conjugating the initial state conjugates the entire fixed-time law on
ambient Hermitian space. -/
theorem matrixCanonicalAffineAmbientOrbit_conjugate (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Measurable f) (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Hermitian N) :
    matrixCanonicalAffineAmbientOrbit η t f (hermitianConjugate U H) =
      matrixCanonicalAffineAmbientOrbit η t (f ∘ hermitianConjugate U) H := by
  let D := matrixNaturalBrownianBasis N
  let B := faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))
  have hm (a : MatrixDriverIndex N) (s : ℝ≥0) : Measurable (B.B a s) :=
    ((B.adapted a s).mono (B.filtration.le s)).measurable
  have hpath := faithfulFilteredBrownianBasis_independent_paths (Fintype.card (MatrixDriver N))
  obtain ⟨X⟩ := exists_matrixSDESolution D η H
  obtain ⟨Y⟩ := exists_matrixSDESolution D η (hermitianConjugate U H)
  have hLaw := MatrixSDESolution.unitary_identDistrib_natural B.B B.brownian hm hpath U X Y
  rw [matrixCanonicalAffineAmbientOrbit_eq_terminal η t f hf _ Y,
    matrixCanonicalAffineAmbientOrbit_eq_terminal η t _
      (hf.comp (CauchyMoments.continuous_hermitianConjugate U).measurable) _ X]
  exact ((hLaw.comp (measurable_pi_apply t)).comp hf).integral_eq.symm

/-- A unitary-invariant ambient test has a unitary-invariant affine orbit. -/
theorem matrixCanonicalAffineAmbientOrbit_unitary_invariant (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Measurable f)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) H, f (hermitianConjugate U H) = f H)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Hermitian N) :
    matrixCanonicalAffineAmbientOrbit η t f (hermitianConjugate U H) =
      matrixCanonicalAffineAmbientOrbit η t f H := by
  rw [matrixCanonicalAffineAmbientOrbit_conjugate η t f hf U H]
  congr 1
  funext J
  exact hinv U J

/-- The permutation matrix sends a diagonal indexed by `x` to the diagonal
indexed by `x ∘ σ` under unitary conjugation. -/
noncomputable def matrixPermutationUnitary (σ : Equiv.Perm (Fin N)) :
    Matrix.unitaryGroup (Fin N) ℂ := by
  refine ⟨σ.permMatrix ℂ, ?_⟩
  change star (σ.permMatrix ℂ) * σ.permMatrix ℂ = 1 ∧
    σ.permMatrix ℂ * star (σ.permMatrix ℂ) = 1
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, inv_mul_cancel, Matrix.permMatrix_one, and_self]

theorem hermitianConjugate_matrixPermutationUnitary_diagonal (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) :
    hermitianConjugate (matrixPermutationUnitary σ) (hermitianDiagonal x) =
      hermitianDiagonal (x ∘ σ) := by
  apply Subtype.ext
  rw [hermitianConjugate_coe]
  change σ.permMatrix ℂ * Matrix.diagonal (fun i => (x i : ℂ)) * (σ.permMatrix ℂ)ᴴ =
    Matrix.diagonal (fun i => (x (σ i) : ℂ))
  rw [Matrix.conjTranspose_permMatrix]
  ext i j
  rw [PEquiv.mul_toMatrix_apply]
  change (σ.permMatrix ℂ * Matrix.diagonal (fun k => (x k : ℂ))) i (σ j) = _
  rw [PEquiv.toMatrix_mul_apply]
  change Matrix.diagonal (fun k => (x k : ℂ)) (σ i) (σ j) = _
  simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq]

/-- The diagonal orbit of an invariant test is symmetric under arbitrary
permutations, including at repeated eigenvalues. -/
theorem matrixCanonicalAffineAmbientOrbit_diagonal_symmetric (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Measurable f)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) H, f (hermitianConjugate U H) = f H)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    matrixCanonicalAffineAmbientOrbit η t f (hermitianDiagonal (x ∘ σ)) =
      matrixCanonicalAffineAmbientOrbit η t f (hermitianDiagonal x) := by
  rw [← hermitianConjugate_matrixPermutationUnitary_diagonal]
  exact matrixCanonicalAffineAmbientOrbit_unitary_invariant η t f hf hinv _ _

end ISDE.Finite
