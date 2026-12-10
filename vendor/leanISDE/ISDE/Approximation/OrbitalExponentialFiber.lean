import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The rectangular exponential integral for deriving the orbital Fourier
formula of Olshanski–Vershik, arXiv:math/9601215v1, (5.12), by rank recursion.
That formula supplies the inner orbital integral in (7.14).
The real ascending version is in `InterlacingDiffusions.Analysis.ExponentialDeterminant`.
Here the descending chambers and the last exponent give the order used by
the `θ = 1` orbital kernels. -/

open Finset MeasureTheory
open scoped BigOperators

namespace ISDE.Approximation

private theorem integral_det_pi_complex {k : ℕ} (f : Fin k → ℝ → ℂ)
    (J : Fin k → Set ℝ) (hf : ∀ i j, IntegrableOn (f i) (J j)) :
    (∫ y : Fin k → ℝ in (Set.univ : Set (Fin k)).pi J,
      (Matrix.of (fun i j => f i (y j))).det) =
    (Matrix.of (fun i j => ∫ t in J j, f i t)).det := by
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [Matrix.det_apply', Matrix.of_apply]
  have hint (σ : Equiv.Perm (Fin k)) (i : Fin k) :
      Integrable (f (σ i)) (volume.restrict (J i)) := hf (σ i) i
  rw [integral_finsetSum _ (fun σ _ => (Integrable.fintype_prod (hint σ)).const_mul _)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul, integral_fintype_prod_eq_prod]

private theorem det_lastRow_one_consecutive {k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (k+1)) (Fin (k+1)) R) (hA : ∀ j, A (Fin.last k) j = 1) :
    A.det = (Matrix.of (fun (i j : Fin k) => A i.castSucc j.castSucc - A i.castSucc j.succ)).det := by
  let B : Matrix (Fin (k+1)) (Fin (k+1)) R := Matrix.of (fun i =>
    Fin.lastCases (A i (Fin.last k)) (fun j => A i j.castSucc - A i j.succ))
  have hdet : A.det = B.det := by
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm A,
      ← Matrix.det_submatrix_equiv_self Fin.revPerm B]
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i
      simp [B, Fin.rev_zero]
    · intro i j
      simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, B,
        Matrix.of_apply, Fin.lastCases_castSucc, one_mul, sub_add_cancel]
  have hzero (j : Fin k) : B (Fin.last k) j.castSucc = 0 := by simp [B, hA]
  have hone : B (Fin.last k) (Fin.last k) = 1 := by simp [B, hA]
  have hsign : (-1 : R) ^ (k+k) = 1 := by rw [← two_mul, pow_mul]; simp
  rw [hdet, Matrix.det_succ_row B (Fin.last k), Fin.sum_univ_castSucc]
  simp only [hzero, hone, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last,
    hsign, one_mul, Fin.succAbove_last]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, B, Fin.lastCases_castSucc]

/-- The lower-rank exponential determinant integrated over the descending
interlacing box gives the shifted higher-rank determinant divided by the
same last-coordinate differences that occur in its Vandermonde. -/
theorem integral_orbitalExponentialDet_interlacing {k : ℕ}
    (x z : Fin (k+1) → ℝ) (hx : Antitone x) (hz : Function.Injective z) :
    (∫ y : Fin k → ℝ in {y | ∀ i : Fin k, x i.succ ≤ y i ∧ y i ≤ x i.castSucc},
      (Matrix.of (fun (i j : Fin k) =>
        Complex.exp (Complex.I * (((z i.castSucc - z (Fin.last k)) : ℝ) : ℂ) * (y j : ℂ)))).det) =
    Complex.exp (-Complex.I * (z (Fin.last k) : ℂ) * ∑ j : Fin (k+1), (x j : ℂ)) *
      (Matrix.of (fun (i j : Fin (k+1)) =>
        Complex.exp (Complex.I * (z i : ℂ) * (x j : ℂ)))).det /
      (∏ i : Fin k, Complex.I * (((z i.castSucc - z (Fin.last k)) : ℝ) : ℂ)) := by
  let c (i : Fin k) : ℂ := Complex.I * (((z i.castSucc - z (Fin.last k)) : ℝ) : ℂ)
  let f (i : Fin k) (t : ℝ) := Complex.exp (c i * (t : ℂ))
  let J (j : Fin k) := Set.Icc (x j.succ) (x j.castSucc)
  let F : Matrix (Fin k) (Fin k) ℂ := Matrix.of (fun i j => ∫ t in J j, f i t)
  have hc (i : Fin k) : c i ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun he => Fin.castSucc_ne_last i (hz he)))
  have hbox :
      {y : Fin k → ℝ | ∀ i : Fin k, x i.succ ≤ y i ∧ y i ≤ x i.castSucc} =
        (Set.univ : Set (Fin k)).pi J := by
    ext y
    simp [J, Pi.le_def, forall_and]
  have hIntegral :
      (∫ y : Fin k → ℝ in {y | ∀ i : Fin k, x i.succ ≤ y i ∧ y i ≤ x i.castSucc},
        (Matrix.of (fun (i j : Fin k) => f i (y j))).det) = F.det := by
    rw [hbox]
    apply integral_det_pi_complex f J
    intro i j
    have hcont : Continuous (f i) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  let A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := Matrix.of (fun i j =>
    Complex.exp (Complex.I * (((z i - z (Fin.last k)) : ℝ) : ℂ) * (x j : ℂ)))
  let D : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of (fun i j => A i.castSucc j.castSucc - A i.castSucc j.succ)
  have hLast (j : Fin (k+1)) : A (Fin.last k) j = 1 := by simp [A]
  have hDifference : A.det = D.det := det_lastRow_one_consecutive A hLast
  have hEntry (i j : Fin k) : D i j = c i * F i j := by
    change Complex.exp (c i * (x j.castSucc : ℂ)) - Complex.exp (c i * (x j.succ : ℂ)) =
      c i * ∫ t in Set.Icc (x j.succ) (x j.castSucc), Complex.exp (c i * (t : ℂ))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hx Fin.castSucc_lt_succ.le),
      integral_exp_mul_complex (hc i)]
    field_simp [hc i]
  have hScale : D.det = (∏ i : Fin k, c i) * F.det := by
    have hD : D = Matrix.of (fun i j => c i * F i j) := by
      ext i j
      exact hEntry i j
    rw [hD, Matrix.det_mul_column]
  let E : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
    Matrix.of (fun i j => Complex.exp (Complex.I * (z i : ℂ) * (x j : ℂ)))
  have hA : A = Matrix.of (fun i j =>
      Complex.exp (-Complex.I * (z (Fin.last k) : ℂ) * (x j : ℂ)) * E i j) := by
    ext i j
    simp only [A, E, Matrix.of_apply, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have hPhase :
      A.det = Complex.exp (-Complex.I * (z (Fin.last k) : ℂ) *
        ∑ j : Fin (k+1), (x j : ℂ)) * E.det := by
    rw [hA, Matrix.det_mul_row, ← Complex.exp_sum, Finset.mul_sum]
  change _ = _ * E.det / (∏ i : Fin k, c i)
  rw [hIntegral, ← hPhase, hDifference, hScale]
  exact (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => hc i)).mpr (mul_comm _ _)

end ISDE.Approximation
