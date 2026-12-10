module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Hilbert–Schmidt control of Hermitian functional calculus

The entry-square energy is literal and does not change the matrix norm instance.
-/

@[expose] public section

open Matrix Unitary
open scoped Matrix.Norms.L2Operator BigOperators NNReal MatrixOrder ComplexOrder

namespace MatrixBougerol.HermitianFunctionalLipschitz

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixEnergy (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

omit [DecidableEq n] in
lemma matrixEnergy_eq_trace (A : Matrix n n ℂ) :
    matrixEnergy A = (Matrix.trace (Aᴴ * A)).re := by
  simp only [matrixEnergy, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.conj_mul']
  norm_cast

lemma matrixEnergy_unitary_left (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    matrixEnergy ((U : Matrix n n ℂ) * A) = matrixEnergy A := by
  rw [matrixEnergy_eq_trace, matrixEnergy_eq_trace, Matrix.conjTranspose_mul]
  have hu : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, hu, Matrix.one_mul]

lemma matrixEnergy_unitary_right (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    matrixEnergy (A * (U : Matrix n n ℂ)) = matrixEnergy A := by
  rw [matrixEnergy_eq_trace, matrixEnergy_eq_trace, Matrix.conjTranspose_mul]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hu : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

lemma crossbasis_diagonal_difference
    (U V : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    (star U : Matrix n n ℂ) *
      ((U : Matrix n n ℂ) * diagonal a * (star U : Matrix n n ℂ) -
       (V : Matrix n n ℂ) * diagonal b * (star V : Matrix n n ℂ)) * (V : Matrix n n ℂ) =
      diagonal a * ((star U : Matrix n n ℂ) * (V : Matrix n n ℂ)) -
        ((star U : Matrix n n ℂ) * (V : Matrix n n ℂ)) * diagonal b := by
  simp only [mul_sub, sub_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.mul_one]

lemma hermitian_cfc_energy_le (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) :
    matrixEnergy (cfc f A - cfc f B) ≤ (L : ℝ) ^ 2 * matrixEnergy (A - B) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  have hcross (g : ℝ → ℝ) :
      (star U : Matrix n n ℂ) * (cfc g A - cfc g B) * (V : Matrix n n ℂ) =
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * ((star U : Matrix n n ℂ) * (V : Matrix n n ℂ)) -
          ((star U : Matrix n n ℂ) * (V : Matrix n n ℂ)) * diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
    rw [hA.cfc_eq, hB.cfc_eq]
    exact crossbasis_diagonal_difference U V _ _
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id ℝ A
  have hid' : cfc (fun x : ℝ => x) B = B := cfc_id ℝ B
  have hE (C : Matrix n n ℂ) : matrixEnergy ((star U : Matrix n n ℂ) * C * (V : Matrix n n ℂ)) = matrixEnergy C := by
    rw [matrixEnergy_unitary_right V]
    exact matrixEnergy_unitary_left (star U) C
  have hc0 := hcross (fun x => x)
  simp only [hid, hid'] at hc0
  rw [← hE (cfc f A - cfc f B), ← hE (A - B), hcross f, hc0]
  simp only [matrixEnergy, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := hf.norm_sub_le (hA.eigenvalues i) (hB.eigenvalues j)
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [← sub_mul, mul_comm (((star U : Matrix n n ℂ) * (V : Matrix n n ℂ)) i j), norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_pow] at *
  nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖((star U : Matrix n n ℂ) * (V : Matrix n n ℂ)) i j‖)]

noncomputable def huaPickrellScalar (x : ℝ) : ℝ := Real.sqrt ((1 + x ^ 2) / 2)

lemma huaPickrellScalar_eq_complex_norm (x : ℝ) :
    huaPickrellScalar x = ‖(x : ℂ) + Complex.I‖ / Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hz : ‖(x : ℂ) + Complex.I‖ ^ 2 = 1 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hden : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) hden.le)).mp
  change Real.sqrt ((1 + x ^ 2) / 2) ^ 2 = _
  rw [Real.sq_sqrt (by positivity), div_pow, hs, hz]

lemma huaPickrellScalar_lipschitz :
    LipschitzWith (⟨1 / Real.sqrt 2, by positivity⟩ : ℝ≥0) huaPickrellScalar := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [huaPickrellScalar_eq_complex_norm, huaPickrellScalar_eq_complex_norm, ← sub_div,
    norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  have h := abs_norm_sub_norm_le ((x : ℂ) + Complex.I) ((y : ℂ) + Complex.I)
  have hz : ‖((x : ℂ) + Complex.I) - ((y : ℂ) + Complex.I)‖ = ‖x - y‖ := by
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real]
  rw [hz] at h
  have hd : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  change _ ≤ (1 / Real.sqrt 2) * ‖x - y‖
  simpa only [one_div, inv_mul_eq_div] using div_le_div_of_nonneg_right h hd

lemma huaPickrell_cfc_energy_le (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixEnergy (cfc huaPickrellScalar A - cfc huaPickrellScalar B) ≤
      (1 / 2 : ℝ) * matrixEnergy (A - B) := by
  have h := hermitian_cfc_energy_le A B hA hB huaPickrellScalar _ huaPickrellScalar_lipschitz
  have hs : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change matrixEnergy (cfc huaPickrellScalar A - cfc huaPickrellScalar B) ≤
    (1 / Real.sqrt 2) ^ 2 * matrixEnergy (A - B) at h
  rw [hs] at h
  exact h

/-- Identification with the literal positive matrix square root in (6). -/
lemma huaPickrell_cfc_eq_sqrt (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    cfc huaPickrellScalar A = CFC.sqrt ((1 / 2 : ℝ) • (1 + A ^ 2)) := by
  have hnon : 0 ≤ cfc huaPickrellScalar A :=
    cfc_nonneg fun _ _ => Real.sqrt_nonneg _
  apply (CFC.sqrt_unique (hb := hnon) ?_).symm
  rw [← cfc_mul huaPickrellScalar huaPickrellScalar A
    huaPickrellScalar_lipschitz.continuous.continuousOn
    huaPickrellScalar_lipschitz.continuous.continuousOn]
  have hf : (fun x => huaPickrellScalar x * huaPickrellScalar x) =
      (fun x : ℝ => (1 / 2 : ℝ) * (1 + x ^ 2)) := by
    funext x
    rw [← pow_two, huaPickrellScalar, Real.sq_sqrt (by positivity)]
    ring
  rw [hf, cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ => 1 + x ^ 2) A (by fun_prop),
    cfc_add (a := A) (fun _ : ℝ => 1) (fun x : ℝ => x ^ 2) (by fun_prop) (by fun_prop),
    cfc_const (1 : ℝ) A hA.isSelfAdjoint, cfc_pow_id A 2 hA.isSelfAdjoint]
  simp only [Algebra.algebraMap_eq_smul_one, one_smul]

lemma huaPickrell_sqrt_energy_le (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixEnergy (CFC.sqrt ((1 / 2 : ℝ) • (1 + A ^ 2)) -
      CFC.sqrt ((1 / 2 : ℝ) • (1 + B ^ 2))) ≤
      (1 / 2 : ℝ) * matrixEnergy (A - B) := by
  rw [← huaPickrell_cfc_eq_sqrt A hA, ← huaPickrell_cfc_eq_sqrt B hB]
  exact huaPickrell_cfc_energy_le A B hA hB

end MatrixBougerol.HermitianFunctionalLipschitz
