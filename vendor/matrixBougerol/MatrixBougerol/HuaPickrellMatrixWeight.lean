module

public import MatrixBougerol.ScalarWeight
public import CauchyMoments.HermitianClassObservables
public import CauchyMoments.HermitianObservableMeasurability

/-!
# The spectral Hua–Pickrell matrix weight

The scalar weight from equation (5) is applied by real continuous functional
calculus to the actual Hermitian matrix. Its determinant is the product of
the scalar weights at the eigenvalues, with multiplicities. This records the
spectral interpretation of the unnormalised matrix density in equation (4).
It does not identify a principal power of the entire determinant with that
density, and it makes no normalization or stochastic-invariance assertion.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace MatrixBougerol.HuaPickrellMatrix

/-- The real determinant of the scalar weight applied to a Hermitian matrix.
Every spectral scalar factor is positive, for arbitrary complex `s`. -/
noncomputable def matrixWeight (s : ℂ) (N : ℕ)
    (H : CauchyMoments.HermitianMatrix N) : ℝ :=
  (Matrix.det (cfc (scalarWeight s N) (H : Matrix (Fin N) (Fin N) ℂ))).re

theorem matrixWeight_eq_prod (s : ℂ) (N : ℕ)
    (H : CauchyMoments.HermitianMatrix N) :
    matrixWeight s N H =
      ∏ i : Fin N, scalarWeight s N (H.isHermitian.eigenvalues i) := by
  rw [matrixWeight, CauchyMoments.det_real_cfc_of_isHermitian _ H.isHermitian,
    Complex.ofReal_re]

theorem matrixWeight_pos (s : ℂ) (N : ℕ)
    (H : CauchyMoments.HermitianMatrix N) : 0 < matrixWeight s N H := by
  rw [matrixWeight_eq_prod]
  exact Finset.prod_pos (fun i _ => scalarWeight_pos s N _)

theorem continuous_matrixWeight (s : ℂ) (N : ℕ) :
    Continuous (matrixWeight s N) := by
  have hc : Continuous (fun H : CauchyMoments.HermitianMatrix N =>
      cfc (scalarWeight s N) (H : Matrix (Fin N) (Fin N) ℂ)) := by
    exact Continuous.cfc_of_mem_nhdsSet _ (s := Set.univ) (by simp)
      continuous_subtype_val (fun H => H.property) (continuous_scalarWeight s N).continuousOn
  exact Complex.continuous_re.comp hc.matrix_det

theorem measurable_matrixWeight (s : ℂ) (N : ℕ) :
    Measurable (matrixWeight s N) :=
  (continuous_matrixWeight s N).measurable

theorem matrixWeight_conjugate (s : ℂ) (N : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (H : CauchyMoments.HermitianMatrix N) :
    matrixWeight s N (CauchyMoments.hermitianConjugate U H) = matrixWeight s N H := by
  have he := ((CauchyMoments.hermitianConjugate U H).isHermitian.eigenvalues_eq_eigenvalues_iff
    H.isHermitian).mpr (CauchyMoments.charpoly_hermitianConjugate U H)
  rw [matrixWeight_eq_prod, matrixWeight_eq_prod, he]

theorem matrixWeight_classFunction (s : ℂ) (N : ℕ) :
    CauchyMoments.HermitianClassFunction (matrixWeight s N) :=
  fun U H => matrixWeight_conjugate s N U H

theorem matrixWeight_diagonal (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    matrixWeight s N (CauchyMoments.hermitianDiagonal x) =
      ∏ i : Fin N, scalarWeight s N (x i) := by
  rw [matrixWeight_eq_prod]
  have he := congrArg (fun m : Multiset ℝ => (m.map (scalarWeight s N)).prod)
    (CauchyMoments.hermitianDiagonal_eigenvalues_multiset x)
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using he

end MatrixBougerol.HuaPickrellMatrix
