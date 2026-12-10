module

public import GLNSpde.Finite.LognormalKernel
public import GLNSpde.Draft.Statements
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar moments and Vandermonde normalization in Proposition 2.1.
The checked facts here concern the model-specific coefficients and determinant
algebra. The killed transition kernel still needs Karlin–McGregor. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Matrix

namespace GLNSpde

open Draft

/-- The generator eigenvalue of the scalar monomial `x ^ j` for (23). -/
noncomputable def glPowerRate (θ : ℝ) (n j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) - 1) / 2 + glGeometricDrift θ n * j

private theorem sum_independent_powerRates (a : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) * ((j : ℝ) - 1) / 2 + a * j)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 +
        a * (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Summing the scalar rates in the Vandermonde determinant gives the
normalization constant in Proposition 2.1. -/
theorem sum_glPowerRate (θ : ℝ) (n : ℕ) :
    (∑ j : Fin n, glPowerRate θ n j) = glVandermondeRate θ n := by
  rw [Fin.sum_univ_eq_sum_range (glPowerRate θ n) n]
  unfold glPowerRate
  rw [sum_independent_powerRates]
  unfold glGeometricDrift glVandermondeRate
  ring

/-- A geometric Brownian coordinate has the monomial moments dictated by
the scalar generator. The logarithmic variable is Gaussian with the
precise mean and variance in (24). -/
theorem glGeometric_power_moment {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (θ : ℝ) (n : ℕ) (t : ℝ≥0) (x : ℝ) (j : ℕ) {G : Ω → ℝ}
    (hG : HasLaw G (gaussianReal (glLogDrift θ n * (t : ℝ)) t) P) :
    (∫ ω, (x * Real.exp (G ω)) ^ j ∂P) =
      x ^ j * Real.exp (glPowerRate θ n j * (t : ℝ)) := by
  have h := mgf_gaussianReal hG (j : ℝ)
  unfold mgf at h
  simp_rw [mul_pow, ← Real.exp_nat_mul, integral_const_mul, h]
  congr 2
  rw [glPowerRate, glLogDrift_eq]
  ring

/-- Factoring the scalar moment multipliers out of the columns of the
Vandermonde determinant produces `exp (λ_N t)`. -/
theorem det_glGeometric_power_moments (θ : ℝ) (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    Matrix.det (fun i (j : Fin n) => x i ^ j.val * Real.exp (glPowerRate θ n j * t)) =
      Real.exp (glVandermondeRate θ n * t) * (Matrix.vandermonde x).det := by
  let D : Fin n → ℝ := fun j => Real.exp (glPowerRate θ n j * t)
  have he : (fun i (j : Fin n) => x i ^ j.val * Real.exp (glPowerRate θ n j * t)) =
      Matrix.vandermonde x * Matrix.diagonal D := by
    ext i j
    simp [D, Matrix.mul_diagonal, Matrix.vandermonde]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  simp_rw [D, ← Real.exp_sum, ← Finset.sum_mul, sum_glPowerRate]
  rw [mul_comm]

/-- The logarithmic Vandermonde derivative in the Doob transform adds the
correct interaction drift of (7) on the simple chamber. -/
theorem glFiniteDrift_eq_DoobCorrection {n : ℕ} (θ : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) :
    glFiniteDrift θ x i =
      glGeometricDrift θ n * x i +
        (x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    have hp : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h : (↑(n - 1) : ℝ) + 1 = n := by
      exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
    linarith
  have hpair : (∑ j ∈ Finset.univ.erase i, x i ^ 2 * (x i - x j)⁻¹) =
      (∑ j ∈ Finset.univ.erase i, x i * x j / (x i - x j)) +
      ((Finset.univ.erase i).card : ℝ) * x i := by
    have hc : ((Finset.univ.erase i).card : ℝ) * x i =
        ∑ _ ∈ Finset.univ.erase i, x i := by simp [nsmul_eq_mul]
    rw [hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun he => hji (hx he).symm)
    field_simp [hne]
    ring
  rw [Finset.mul_sum, hpair, hcard]
  unfold glFiniteDrift finiteInteraction glGeometricDrift
  simp only [add_zero]
  ring

end GLNSpde
