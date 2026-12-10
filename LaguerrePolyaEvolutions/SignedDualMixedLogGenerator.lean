module

public import LaguerrePolyaEvolutions.SignedDualMixedNormalization
public import GLNSpde.Finite.LogDoobGenerator

/-! The full Vandermonde on the signed exponential chart. The independent
log generator runs at half physical time as in the pinned GL construction. -/

@[expose] public section
noncomputable section

open GLNSpde InterlacingDiffusions LaguerreGeneral.Internal
open scoped BigOperators Matrix

namespace LaguerrePolyaEvolutions

/-- The geometric chart, retaining each starting sign. -/
def signedExpRow {n : ℕ} (x z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i * Real.exp (z i)

/-- The complete Vandermonde, including the cross-sign factors. -/
def signedLogVandermonde {n : ℕ} (x z : Fin n → ℝ) : ℝ :=
  vandermonde (signedExpRow x z)

theorem contDiff_signedLogVandermonde {n : ℕ} (x : Fin n → ℝ) :
    ContDiff ℝ 2 (signedLogVandermonde x) := by
  change ContDiff ℝ 2 (fun z => signedLogVandermonde x z)
  simp only [signedLogVandermonde, signedExpRow, vandermonde_eq_prod]
  fun_prop

private def exponentLinear {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, (σ i : ℝ) • ContinuousLinearMap.proj i

private theorem exponentLinear_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    exponentLinear σ z = ∑ i, (σ i : ℝ) * z i := by
  simp [exponentLinear, smul_eq_mul]

private theorem exponentLinear_basis {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    exponentLinear σ (Pi.single i 1) = (σ i : ℝ) := by
  rw [exponentLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

private def termCoefficient {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, x i ^ (σ i).val

private theorem signedLogVandermonde_sum {n : ℕ} (x z : Fin n → ℝ) :
    signedLogVandermonde x z = ∑ σ : Equiv.Perm (Fin n),
      termCoefficient x σ * Real.exp (exponentLinear σ z) := by
  rw [signedLogVandermonde, vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [termCoefficient, Matrix.transpose_apply, Matrix.vandermonde_apply,
    signedExpRow, mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum,
    exponentLinear_apply, mul_assoc]

private theorem fderiv_signedLogVandermonde {n : ℕ} (x z : Fin n → ℝ) :
    fderiv ℝ (signedLogVandermonde x) z =
      ∑ σ : Equiv.Perm (Fin n), termCoefficient x σ •
        (Real.exp (exponentLinear σ z) • exponentLinear σ) := by
  have hf (σ : Equiv.Perm (Fin n)) :=
    ((exponentLinear σ).hasFDerivAt (x := z)).exp.const_mul (termCoefficient x σ)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hf σ)
  rw [show (fun z => ∑ σ : Equiv.Perm (Fin n),
    termCoefficient x σ * Real.exp (exponentLinear σ z)) = signedLogVandermonde x from
      funext fun z => (signedLogVandermonde_sum x z).symm] at h
  exact h.fderiv

private theorem vectorPartial_signedLogVandermonde_sum {n : ℕ} (x z : Fin n → ℝ) (i : Fin n) :
    vectorPartial (signedLogVandermonde x) i z =
      ∑ σ : Equiv.Perm (Fin n), (termCoefficient x σ * Real.exp (exponentLinear σ z)) * (σ i : ℝ) := by
  simp only [vectorPartial, fderiv_signedLogVandermonde, sum_apply,
    smul_apply, exponentLinear_basis, smul_eq_mul, mul_assoc]

private theorem vectorSecondPartial_signedLogVandermonde_sum {n : ℕ}
    (x z : Fin n → ℝ) (i j : Fin n) :
    vectorSecondPartial (signedLogVandermonde x) i j z =
      ∑ σ : Equiv.Perm (Fin n),
        (termCoefficient x σ * Real.exp (exponentLinear σ z)) * (σ i : ℝ) * (σ j : ℝ) := by
  have hf (σ : Equiv.Perm (Fin n)) :=
    (((exponentLinear σ).hasFDerivAt (x := z)).exp.smul_const (exponentLinear σ)).const_smul
      (termCoefficient x σ)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hf σ)
  change HasFDerivAt (fun z : Fin n → ℝ => ∑ σ : Equiv.Perm (Fin n),
    termCoefficient x σ • (Real.exp (exponentLinear σ z) • exponentLinear σ)) _ z at h
  rw [show (fun z : Fin n → ℝ => ∑ σ : Equiv.Perm (Fin n),
      termCoefficient x σ • (Real.exp (exponentLinear σ z) • exponentLinear σ)) =
        fderiv ℝ (signedLogVandermonde x) from funext fun z => (fderiv_signedLogVandermonde x z).symm] at h
  rw [vectorSecondPartial, h.fderiv, sum_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    exponentLinear_basis, smul_eq_mul]
  ring

/-- The full signed Vandermonde is an eigenfunction on the entire ambient
log space, including collision states and all choices of initial signs. -/
theorem glLogBaseGenerator_signedLogVandermonde {n : ℕ} (θ : ℝ) (x z : Fin n → ℝ) :
    glLogBaseGenerator θ (signedLogVandermonde x) z =
      glVandermondeRate θ n * signedLogVandermonde x z := by
  rw [glLogBaseGenerator, signedLogVandermonde_sum]
  simp_rw [vectorPartial_signedLogVandermonde_sum, vectorSecondPartial_signedLogVandermonde_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have h (i : Fin n) :
      glLogDrift θ n * (termCoefficient x σ * Real.exp (exponentLinear σ z) * (σ i : ℝ)) +
        1 / 2 * (termCoefficient x σ * Real.exp (exponentLinear σ z) * (σ i : ℝ) * (σ i : ℝ)) =
      (termCoefficient x σ * Real.exp (exponentLinear σ z)) * glPowerRate θ n (σ i) := by
    rw [glPowerRate, glLogDrift_eq]
    ring
  simp_rw [h, ← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun j : Fin n => glPowerRate θ n j), sum_glPowerRate, mul_comm]

end LaguerrePolyaEvolutions
