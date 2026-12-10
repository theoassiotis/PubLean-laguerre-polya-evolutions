module

public import InverseWishart.LaguerreProjection
public import InverseWishart.ProjectionProduct
public import InverseWishart.ReciprocalDensity

/-! The squared Vandermonde form of the full-rank Laguerre projection determinant. -/

@[expose] public section

open scoped BigOperators Classical
open Matrix Finset

namespace InverseWishart

open Draft

noncomputable def laguerreNormProduct (ν : ℝ) (N : ℕ) : ℝ :=
  ∏ i : Fin N, laguerreNormSq ν i

theorem laguerreNormProduct_pos {ν : ℝ} (hν : -1 < ν) (N : ℕ) :
    0 < laguerreNormProduct ν N :=
  Finset.prod_pos fun i _ => laguerreNormSq_pos hν i

/-- The ordinary rank-N eigendensity is the projection determinant times the norm product. -/
theorem laguerre_density_eq_norm_mul_kernelDet (ν : ℝ) (hν : -1 < ν) {N : ℕ}
    (x : Fin N → Positive) :
    InverseWishart.vandermonde (fun i => (x i).val) ^ 2 *
      (∏ i, laguerreWeight ν (x i).val) =
        laguerreNormProduct ν N * kernelDet (laguerreKernel ν N) x := by
  let v : Fin N → ℝ := fun i => (x i).val
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => monicLaguerre ν j (v i)
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => laguerreWavefunction ν j (x i)
  have hA : A = Matrix.diagonal (fun i => Real.sqrt (laguerreWeight ν (v i))) *
      P * Matrix.diagonal (fun i : Fin N => (Real.sqrt (laguerreNormSq ν i))⁻¹) := by
    ext i j
    simp [A, P, v, laguerreWavefunction, div_eq_mul_inv]
  have hK : (Matrix.of (fun i j : Fin N => laguerreKernel ν N (x i) (x j))) =
      A * A.transpose := by
    ext i j
    simp [laguerreKernel_eq_projection ν hν, A, Matrix.mul_apply]
  have hP : P.det = (Matrix.vandermonde v).det := by
    have he := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
      (fun (i : Fin N) => monicLaguerrePolynomial ν i)
      (fun i => (monicLaguerrePolynomial_degree ν hν i).1)
      (fun i => (monicLaguerrePolynomial_degree ν hν i).2)
    simpa only [eval_monicLaguerrePolynomial ν hν, P] using he.symm
  have hw (i : Fin N) : (Real.sqrt (laguerreWeight ν (v i))) ^ 2 = laguerreWeight ν (v i) :=
    Real.sq_sqrt (laguerreWeight_pos ν (x i)).le
  have hn (i : Fin N) : (Real.sqrt (laguerreNormSq ν i)) ^ 2 = laguerreNormSq ν i :=
    Real.sq_sqrt (laguerreNormSq_pos hν i).le
  rw [kernelDet, hK, Matrix.det_mul, Matrix.det_transpose, ← sq, hA,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hP]
  simp only [mul_pow, ← Finset.prod_pow, inv_pow, hw, hn, Finset.prod_inv_distrib,
    matrix_det_vandermonde_sq]
  change _ = laguerreNormProduct ν N * ((_ * _) * (laguerreNormProduct ν N)⁻¹)
  field_simp [(laguerreNormProduct_pos hν N).ne']
  ring

end InverseWishart
