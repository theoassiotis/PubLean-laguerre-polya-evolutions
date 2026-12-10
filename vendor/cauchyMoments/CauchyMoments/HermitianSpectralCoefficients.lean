/- A faithful unordered spectral statistic on the actual Hermitian space. -/
module
public import CauchyMoments.HermitianSpectralMeasure
public import CauchyMoments.HermitianBorderSpectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.Topology.Algebra.MvPolynomial

public section
noncomputable section
open Matrix Polynomial MeasureTheory
namespace CauchyMoments

/-- The lower `N` coefficients of the literal characteristic polynomial.
The omitted leading coefficient is one for every `N × N` matrix. -/
@[expose] def hermitianSpectralCoefficients (N : ℕ) (H : HermitianMatrix N) : Fin N → ℂ :=
  fun d => (H : Matrix (Fin N) (Fin N) ℂ).charpoly.coeff d.val

/-- The same unordered statistic on the real labeled eigenvalue space,
using the literal product of its linear factors. -/
@[expose] def eigenvalueSpectralCoefficients (N : ℕ) (lam : Fin N → ℝ) : Fin N → ℂ :=
  fun d => (∏ i : Fin N, (X-C (lam i : ℂ))).coeff d.val

theorem continuous_matrix_charpoly_coeff (N d : ℕ) :
    Continuous (fun H : Matrix (Fin N) (Fin N) ℂ => H.charpoly.coeff d) := by
  let p := (Matrix.charpoly.univ ℂ (Fin N)).coeff d
  have hentries : Continuous (fun H : Matrix (Fin N) (Fin N) ℂ =>
      fun ij : Fin N × Fin N => H ij.1 ij.2) :=
    continuous_pi (fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))
  have he (H : Matrix (Fin N) (Fin N) ℂ) :
      MvPolynomial.eval (fun ij : Fin N × Fin N => H ij.1 ij.2) p=H.charpoly.coeff d :=
    Matrix.charpoly.univ_coeff_eval₂Hom (Fin N) (RingHom.id ℂ) _ d
  convert (MvPolynomial.continuous_eval p).comp hentries using 1
  funext H
  exact (he H).symm

theorem continuous_hermitianSpectralCoefficients (N : ℕ) :
    Continuous (hermitianSpectralCoefficients N) := by
  apply continuous_pi
  intro d
  exact (continuous_matrix_charpoly_coeff N d.val).comp continuous_subtype_val

theorem measurable_hermitianSpectralCoefficients (N : ℕ) :
    Measurable (hermitianSpectralCoefficients N) :=
  (continuous_hermitianSpectralCoefficients N).measurable

theorem hermitianSpectralCoefficients_classFunction (N : ℕ) :
    HermitianClassFunction (hermitianSpectralCoefficients N) := by
  intro U H
  funext d
  exact congrArg (fun p : ℂ[X] => p.coeff d.val) (charpoly_hermitianConjugate U H)

private theorem hermitian_charpoly_coeff_dim {N : ℕ} (H : HermitianMatrix N) :
    (H : Matrix (Fin N) (Fin N) ℂ).charpoly.coeff N=1 := by
  have hm := Matrix.charpoly_monic (H : Matrix (Fin N) (Fin N) ℂ)
  simpa only [Polynomial.leadingCoeff,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using hm.leadingCoeff

/-- These finitely many coefficients determine the full monic characteristic polynomial. -/
theorem hermitianSpectralCoefficients_eq_iff_charpoly_eq {N : ℕ} (H K : HermitianMatrix N) :
    hermitianSpectralCoefficients N H=hermitianSpectralCoefficients N K ↔
      (H : Matrix (Fin N) (Fin N) ℂ).charpoly=(K : Matrix (Fin N) (Fin N) ℂ).charpoly := by
  constructor
  · intro he
    ext d
    by_cases hd : d<N
    · exact congrFun he ⟨d,hd⟩
    · by_cases hdim : d=N
      · subst d
        rw [hermitian_charpoly_coeff_dim,hermitian_charpoly_coeff_dim]
      · have hlarge : N<d := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by
          rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; exact hlarge),
          coeff_eq_zero_of_natDegree_lt (by
            rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; exact hlarge)]
  · intro he
    funext d
    exact congrArg (fun p : ℂ[X] => p.coeff d.val) he

/-- The statistic separates precisely the actual Hermitian unitary orbits. -/
theorem hermitianSpectralCoefficients_eq_iff_unitary_conjugate {N : ℕ} (H K : HermitianMatrix N) :
    hermitianSpectralCoefficients N H=hermitianSpectralCoefficients N K ↔
      ∃ U : Matrix.unitaryGroup (Fin N) ℂ, H=hermitianConjugate U K := by
  constructor
  · intro he
    obtain ⟨U,hU⟩ := unitary_similarity_of_isHermitian_charpoly_eq
      (H : Matrix (Fin N) (Fin N) ℂ) (K : Matrix (Fin N) (Fin N) ℂ)
      (HermitianMatrix.isHermitian H) (HermitianMatrix.isHermitian K)
      ((hermitianSpectralCoefficients_eq_iff_charpoly_eq H K).mp he)
    refine ⟨U,?_⟩
    apply Subtype.ext
    exact hU
  · rintro ⟨U,rfl⟩
    exact hermitianSpectralCoefficients_classFunction N U K

theorem hermitianSpectralCoefficients_diagonal (N : ℕ) (lam : Fin N → ℝ) :
    hermitianSpectralCoefficients N (hermitianDiagonal lam)=eigenvalueSpectralCoefficients N lam := by
  funext d
  exact congrArg (fun p : ℂ[X] => p.coeff d.val) (Matrix.charpoly_diagonal (fun i : Fin N => (lam i : ℂ)))

theorem measurable_eigenvalueSpectralCoefficients (N : ℕ) :
    Measurable (eigenvalueSpectralCoefficients N) := by
  have hd : Measurable (fun lam : Fin N → ℝ => hermitianDiagonal lam) :=
    measurable_hermitianDiagonal N
  have he := (measurable_hermitianSpectralCoefficients N).comp hd
  simpa only [Function.comp_def,hermitianSpectralCoefficients_diagonal] using he

/-- Equality of the actual unordered spectral laws, presented by all lower
characteristic-polynomial coefficients rather than a selected eigenvalue tuple. -/
theorem map_hermitianCauchyMeasure_spectralCoefficients (s : ℝ) (N : ℕ) (hs : 0<s) :
    Measure.map (hermitianSpectralCoefficients N) (hermitianCauchyMeasure s N hs)=
      Measure.map (eigenvalueSpectralCoefficients N) (cauchyEigenvalueMeasure s N hs) := by
  have he := map_hermitianCauchyMeasure_classStatistic s N hs (hermitianSpectralCoefficients N)
    (measurable_hermitianSpectralCoefficients N) (hermitianSpectralCoefficients_classFunction N)
  simpa only [hermitianSpectralCoefficients_diagonal] using he

end CauchyMoments
end
