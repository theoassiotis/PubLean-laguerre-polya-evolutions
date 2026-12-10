module

public import OV.HermitianSpectrum
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # Unitary conjugacy and the ordered spectrum -/

@[expose] public section

open Matrix MeasureTheory Set Unitary

namespace OV.MatrixModel

abbrev UnitaryMatrix (N : ℕ) := unitary (Matrix (Fin N) (Fin N) ℂ)

noncomputable def diagonal {N : ℕ} (x : Tuple N) : Hermitian N :=
  ⟨Matrix.diagonal (fun i => (x.x i : ℂ)), Matrix.isHermitian_diagonal_iff.mpr
    (fun _ => by simp [IsSelfAdjoint])⟩

theorem continuous_diagonal (N : ℕ) : Continuous (@diagonal N) := by
  apply Continuous.subtype_mk
  exact (continuous_pi (fun i => Complex.continuous_ofReal.comp (Tuple.continuous_entry i))).matrix_diagonal

@[simp] theorem eigenvalues_diagonal {N : ℕ} (x : Tuple N) : eigenvalues (diagonal x) = x := by
  apply Orbital.rootPolynomial_injective N
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_eigenvalues (diagonal x) t]
  simp only [diagonal, Matrix.charpoly_diagonal, Orbital.rootPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_prod, Complex.ofReal_sub]

/-- Concrete unitary conjugation, retaining the Hermitian constraint. -/
def conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) : Hermitian N :=
  ⟨(U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ), by
    change star ((U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ)) = _
    simp only [star_mul, star_star, A.property.star_eq, mul_assoc]⟩

theorem continuous_conjugate (N : ℕ) :
    Continuous (fun p : UnitaryMatrix N × Hermitian N => conjugate p.1 p.2) := by
  apply Continuous.subtype_mk
  have hU : Continuous (fun p : UnitaryMatrix N × Hermitian N =>
      (p.1 : Matrix (Fin N) (Fin N) ℂ)) := continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun p : UnitaryMatrix N × Hermitian N => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hU.matrix_mul hA).matrix_mul hU.star

theorem charpoly_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    (conjugate U A).val.charpoly = A.val.charpoly := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ)).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← mul_assoc]
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
  rw [hU, one_mul]

theorem eigenvalues_eq_of_charpoly_eq {N : ℕ} {A B : Hermitian N}
    (h : A.val.charpoly = B.val.charpoly) : eigenvalues A = eigenvalues B := by
  apply Orbital.rootPolynomial_injective N
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_eigenvalues A t, ← charpoly_eval_eigenvalues B t, h]

@[simp] theorem eigenvalues_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    eigenvalues (conjugate U A) = eigenvalues A :=
  eigenvalues_eq_of_charpoly_eq (charpoly_conjugate U A)

/-- Equality of ordered spectra is precisely equality of unitary orbits. -/
theorem eigenvalues_eq_iff_conjugate {N : ℕ} (A B : Hermitian N) :
    eigenvalues A = eigenvalues B ↔ ∃ U : UnitaryMatrix N, conjugate U A = B := by
  constructor
  · intro hs
    have hc : A.val.charpoly = B.val.charpoly := by rw [charpoly_eq A, charpoly_eq B, hs]
    have heig := (A.property.eigenvalues_eq_eigenvalues_iff B.property).mpr hc
    let U := B.property.eigenvectorUnitary * star A.property.eigenvectorUnitary
    refine ⟨U, ?_⟩
    apply Subtype.ext
    change conjStarAlgAut ℂ _ U A.val = B.val
    rw [show U = B.property.eigenvectorUnitary * star A.property.eigenvectorUnitary from rfl,
      conjStarAlgAut_mul_apply, A.property.conjStarAlgAut_star_eigenvectorUnitary, heig]
    exact B.property.spectral_theorem.symm
  · rintro ⟨U, rfl⟩
    exact (eigenvalues_conjugate U A).symm

end OV.MatrixModel
