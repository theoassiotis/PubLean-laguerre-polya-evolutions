module

public import OV.StateSpaces
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Finite and infinite Hermitian matrix state spaces -/

@[expose] public section

open MeasureTheory Set Matrix

namespace OV.MatrixModel

abbrev Hermitian (N : ℕ) := {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}
abbrev InfiniteHermitian := {A : Matrix ℕ ℕ ℂ // A.IsHermitian}

instance matrix_polish {m n : Type*} [Countable m] [Countable n] :
    PolishSpace (Matrix m n ℂ) := inferInstanceAs (PolishSpace (m → n → ℂ))

instance (N : ℕ) : PolishSpace (Hermitian N) := (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).polishSpace
instance : PolishSpace InfiniteHermitian := (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).polishSpace

theorem hermitian_standardBorelSpace (N : ℕ) : StandardBorelSpace (Hermitian N) := inferInstance
theorem infiniteHermitian_standardBorelSpace : StandardBorelSpace InfiniteHermitian := inferInstance

/-- The principal N-by-N corner of an infinite Hermitian matrix. -/
def corner (N : ℕ) (A : InfiniteHermitian) : Hermitian N :=
  ⟨A.val.submatrix Fin.val Fin.val, A.property.submatrix Fin.val⟩

theorem continuous_corner (N : ℕ) : Continuous (corner N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply j.val).comp ((continuous_apply i.val).comp continuous_subtype_val)

theorem measurable_corner (N : ℕ) : Measurable (corner N) := (continuous_corner N).measurable

/-- Principal-corner restriction between two finite levels. -/
def restrict {K N : ℕ} (h : K ≤ N) (A : Hermitian N) : Hermitian K :=
  ⟨A.val.submatrix (Fin.castLE h) (Fin.castLE h), A.property.submatrix (Fin.castLE h)⟩

theorem continuous_restrict {K N : ℕ} (h : K ≤ N) : Continuous (restrict h) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (Fin.castLE h j)).comp
    ((continuous_apply (Fin.castLE h i)).comp continuous_subtype_val)

@[simp] theorem restrict_corner {K N : ℕ} (h : K ≤ N) (A : InfiniteHermitian) :
    restrict h (corner N A) = corner K A := rfl

@[simp] theorem restrict_self {N : ℕ} (A : Hermitian N) : restrict (le_refl N) A = A := rfl

theorem restrict_comp {K M N : ℕ} (hKM : K ≤ M) (hMN : M ≤ N) (A : Hermitian N) :
    restrict hKM (restrict hMN A) = restrict (hKM.trans hMN) A := rfl

/-- The decreasing eigenvalue tuple, retaining all multiplicities. -/
noncomputable def eigenvalues {N : ℕ} (A : Hermitian N) : Tuple N where
  x i := A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)
  ordered := fun _ _ h => A.property.eigenvalues₀_antitone h

/-- Products over the library's spectral indexing equal products over our ordered tuple. -/
theorem prod_eigenvalues {N : ℕ} (A : Hermitian N) {R : Type*} [CommMonoid R] (f : ℝ → R) :
    (∏ i : Fin N, f (A.property.eigenvalues i)) = ∏ i : Fin N, f ((eigenvalues A).x i) := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  calc
    _ = ∏ i : Fin (Fintype.card (Fin N)), f (A.property.eigenvalues₀ i) :=
      Equiv.prod_comp e _
    _ = _ := (Equiv.prod_comp (finCongr (Fintype.card_fin N).symm)
      (fun i => f (A.property.eigenvalues₀ i))).symm

/-- The characteristic polynomial has exactly the displayed ordered eigenvalues. -/
theorem charpoly_eq {N : ℕ} (A : Hermitian N) :
    A.val.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C ((eigenvalues A).x i : ℂ)) := by
  rw [A.property.charpoly_eq]
  exact prod_eigenvalues A (fun t : ℝ => Polynomial.X - Polynomial.C (t : ℂ))

/-- Invariance of determinant under unitary conjugation. -/
theorem det_unitary_conjugate {N : ℕ} (U : unitary (Matrix (Fin N) (Fin N) ℂ))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det ((U : Matrix (Fin N) (Fin N) ℂ) * A * (star U : Matrix (Fin N) (Fin N) ℂ)) =
      Matrix.det A := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have h := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  rw [Matrix.det_mul, Matrix.det_one] at h
  simp only [Unitary.coe_star] at h
  calc
    _ = Matrix.det A * (Matrix.det (U : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.det (star U : Matrix (Fin N) (Fin N) ℂ)) := by ring
    _ = _ := by rw [h, mul_one]

/-- The determinant–eigenvalue product identity, with no distinctness hypothesis. -/
theorem det_one_sub_smul {N : ℕ} (A : Hermitian N) (z : ℂ) :
    Matrix.det (1 - z • A.val) = ∏ i : Fin N, (1 - z * ((eigenvalues A).x i : ℂ)) := by
  let U := A.property.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (A.property.eigenvalues i : ℂ))
  have he : A.val = (U : Matrix (Fin N) (Fin N) ℂ) * D *
      (star U : Matrix (Fin N) (Fin N) ℂ) := A.property.spectral_theorem
  have hmat : 1 - z • A.val = (U : Matrix (Fin N) (Fin N) ℂ) * (1 - z • D) *
      (star U : Matrix (Fin N) (Fin N) ℂ) := by
    have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
    rw [he, mul_sub, sub_mul, mul_one, hU]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmat, det_unitary_conjugate]
  have hd : (1 - z • D) = Matrix.diagonal (fun i => 1 - z * (A.property.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, hij]
  rw [hd, Matrix.det_diagonal]
  exact prod_eigenvalues A (fun t : ℝ => (1 : ℂ) - z * (t : ℂ))

/-- The scaled identity in Theorem 3.1. -/
theorem det_scaled_corner (A : InfiniteHermitian) (N : ℕ) (z : ℂ) :
    Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val) =
      ((eigenvalues (corner N A)).normalize).polynomial z := by
  rw [det_one_sub_smul, Tuple.normalize_polynomial]
  rfl

end OV.MatrixModel
