import LaguerrePolyaEvolutions.SignedDualMixedNormalization
import ISDE.Finite.VandermondeTransform

/-! The exact differential Doob transform in Assiotis–Li (39). The
affine eigenfunction theorem supplies the independent polynomial calculation.
Translation invariance of the Vandermonde removes its constant drift. -/

noncomputable section

open scoped BigOperators ContDiff
open Finset
open GLNSpde
open InterlacingDiffusions
open ISDE.Approximation

namespace LaguerrePolyaEvolutions

private def coordinateSlice {n : ℕ} (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ)
    (i : Fin n) (r : ℝ) : ℝ := f (Function.update u i r)

private def coordinateDeriv {n : ℕ} (j : ℕ) (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ)
    (i : Fin n) : ℝ := iteratedDeriv j (coordinateSlice f u i) (u i)

/-- The independent generator (L_0) from (39), applied to real tests. -/
def signedDualIndependentOperator {n : ℕ} (a : ℝ) (f : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  ∑ i, ((u i)^2 * coordinateDeriv 2 f u i +
    signedDualScalarDrift a n * u i * coordinateDeriv 1 f u i)

/-- The interacting operator (A_n^{(a)}) from (36), applied to real tests. -/
def signedDualInteractionOperator {n : ℕ} (a : ℝ) (f : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  ∑ i, ((u i)^2 * coordinateDeriv 2 f u i + signedDualDrift a u i * coordinateDeriv 1 f u i)

private theorem sum_inv_sub_eq_zero {n : ℕ} (u : Fin n → ℝ) :
    (∑ i, ∑ j ∈ univ.erase i, (u i - u j)⁻¹) = 0 := by
  let g (i j : Fin n) := (u i - u j)⁻¹
  have hsum (i : Fin n) : (∑ j ∈ univ.erase i, g i j) = ∑ j, g i j := by
    simpa only [g, sub_self, inv_zero, add_zero] using
      Finset.sum_erase_add univ (g i) (mem_univ i)
  have hanti (i j : Fin n) : g j i = -g i j := by
    change (u j - u i)⁻¹ = -((u i - u j)⁻¹)
    rw [show u j - u i = -(u i - u j) by ring, inv_neg]
  change (∑ i, ∑ j ∈ univ.erase i, g i j) = 0
  simp_rw [hsum]
  have h : (∑ i, ∑ j, g i j) = -(∑ i, ∑ j, g i j) := by
    calc
      _ = ∑ i, ∑ j, g j i := Finset.sum_comm
      _ = ∑ i, ∑ j, -g i j := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
      _ = _ := by simp_rw [Finset.sum_neg_distrib]
  linarith

private theorem coordinateDeriv_descendingVandermonde {n : ℕ} (u : Fin n → ℝ)
    (hu : Function.Injective u) (i : Fin n) :
    coordinateDeriv 1 descendingVandermonde u i =
      descendingVandermonde u * ∑ j ∈ univ.erase i, (u i - u j)⁻¹ := by
  rw [coordinateDeriv, iteratedDeriv_one]
  exact ISDE.Finite.deriv_descendingVandermonde_coordinate u hu i

private theorem sum_coordinateDeriv_descendingVandermonde {n : ℕ} (u : Fin n → ℝ)
    (hu : Function.Injective u) : (∑ i, coordinateDeriv 1 descendingVandermonde u i) = 0 := by
  simp_rw [coordinateDeriv_descendingVandermonde u hu, ← Finset.mul_sum,
    sum_inv_sub_eq_zero, mul_zero]

private theorem twice_affine_independentGenerator {n : ℕ} (a : ℝ) (f : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) :
    2 * ISDE.Finite.independentGenerator (2*a) f u =
      signedDualIndependentOperator a f u + ∑ i, coordinateDeriv 1 f u i := by
  unfold ISDE.Finite.independentGenerator signedDualIndependentOperator
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold ISDE.Finite.scalarGenerator coordinateDeriv coordinateSlice signedDualScalarDrift
  ring

private theorem descendingVandermonde_eigen {n : ℕ} (a : ℝ) (u : Fin n → ℝ)
    (hu : Function.Injective u) :
    signedDualIndependentOperator a descendingVandermonde u =
      signedDualVandermondeRate a n * descendingVandermonde u := by
  have h := twice_affine_independentGenerator a descendingVandermonde u
  rw [ISDE.Finite.independentGenerator_descendingVandermonde,
    sum_coordinateDeriv_descendingVandermonde u hu, add_zero] at h
  rw [← h, signedDualVandermondeRate_eq, ISDE.Finite.vandermondeEigenvalue]
  ring

private theorem signedDualIndependentOperator_mul {n : ℕ} (a : ℝ)
    {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (u : Fin n → ℝ) :
    signedDualIndependentOperator a (fun y => f y * g y) u =
      f u * signedDualIndependentOperator a g u + g u * signedDualIndependentOperator a f u +
        ∑ i, 2 * (u i)^2 * coordinateDeriv 1 f u i * coordinateDeriv 1 g u i := by
  have h (i : Fin n) :
      ContDiff ℝ 2 (coordinateSlice f u i) ∧ ContDiff ℝ 2 (coordinateSlice g u i) := by
    exact ⟨hf.comp ((ISDE.Finite.contDiff_update_coordinate u i).of_le (by simp)),
      hg.comp ((ISDE.Finite.contDiff_update_coordinate u i).of_le (by simp))⟩
  simp only [signedDualIndependentOperator, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h₂ := iteratedDeriv_fun_mul (n := 2) (x := u i)
    (h i).1.contDiffAt (h i).2.contDiffAt
  have h₁ := iteratedDeriv_fun_mul (n := 1) (x := u i)
    (((h i).1.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).contDiffAt
    (((h i).2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).contDiffAt
  simp only [coordinateDeriv]
  change (u i)^2 * iteratedDeriv 2 (fun r => coordinateSlice f u i r * coordinateSlice g u i r) (u i) +
    signedDualScalarDrift a n * u i *
      iteratedDeriv 1 (fun r => coordinateSlice f u i r * coordinateSlice g u i r) (u i) = _
  rw [h₂, h₁]
  norm_num [Finset.sum_range_succ, coordinateSlice, Function.update_eq_self]
  ring

private theorem signedDualInteractionOperator_eq_bare_add {n : ℕ} (a : ℝ)
    (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (hu : Function.Injective u) :
    signedDualInteractionOperator a f u =
      signedDualIndependentOperator a f u +
        ∑ i, 2 * (u i)^2 * (∑ j ∈ univ.erase i, (u i - u j)⁻¹) * coordinateDeriv 1 f u i := by
  unfold signedDualIndependentOperator signedDualInteractionOperator
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [signedDualDrift_eq_glFiniteDrift, glFiniteDrift_eq_DoobCorrection _ _ hu,
    signedDualScalarDrift_eq]
  ring

private theorem signedDualIndependentOperator_mul_descending {n : ℕ} (a : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (u : Fin n → ℝ) (hu : Function.Injective u) :
    signedDualIndependentOperator a (fun y => descendingVandermonde y * f y) u =
      descendingVandermonde u *
        (signedDualInteractionOperator a f u + signedDualVandermondeRate a n * f u) := by
  rw [signedDualIndependentOperator_mul a (contDiff_descendingVandermonde.of_le (by simp)) hf,
    descendingVandermonde_eigen a u hu, signedDualInteractionOperator_eq_bare_add a f u hu]
  simp_rw [coordinateDeriv_descendingVandermonde u hu]
  have hsum : (∑ i, 2 * (u i)^2 *
      (descendingVandermonde u * ∑ j ∈ univ.erase i, (u i - u j)⁻¹) * coordinateDeriv 1 f u i) =
      descendingVandermonde u * (∑ i, 2 * (u i)^2 *
        (∑ j ∈ univ.erase i, (u i - u j)⁻¹) * coordinateDeriv 1 f u i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

private def vandermondeOrientation (n : ℕ) : ℝ :=
  ∏ i : Fin n, (-1 : ℝ) ^ (Finset.Ioi i).card

private theorem vandermondeOrientation_ne_zero (n : ℕ) : vandermondeOrientation n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)

private theorem descendingVandermonde_eq_orientation {n : ℕ} (u : Fin n → ℝ) :
    descendingVandermonde u = vandermondeOrientation n * vandermonde u := by
  rw [descendingVandermonde_eq_product, vandermonde, Matrix.det_vandermonde,
    vandermondeOrientation, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Finset.prod_const, Finset.prod_mul_distrib, neg_one_mul, neg_sub] using
    (Finset.prod_mul_distrib (s := Finset.Ioi i)
      (f := fun _ => (-1 : ℝ)) (g := fun j => u j - u i))

/-- The derivative of the signed-chamber Vandermonde in one physical slot. -/
theorem hasDerivAt_vandermonde_coordinate {n : ℕ} (u : Fin n → ℝ)
    (hu : Function.Injective u) (i : Fin n) :
    HasDerivAt (fun r => vandermonde (Function.update u i r))
      (vandermonde u * ∑ j ∈ univ.erase i, (u i - u j)⁻¹) (u i) := by
  have hd : Differentiable ℝ (fun r => vandermonde (Function.update u i r)) := by
    apply Differentiable.comp (g := vandermonde)
    · change Differentiable ℝ (fun x : Fin n → ℝ => vandermonde x)
      simp only [vandermonde_eq_prod]
      fun_prop
    · exact (ISDE.Finite.contDiff_update_coordinate u i).differentiable (by simp)
  convert (hd (u i)).hasDerivAt using 1
  have h := coordinateDeriv_descendingVandermonde u hu i
  rw [coordinateDeriv, iteratedDeriv_one] at h
  change deriv (fun r => descendingVandermonde (Function.update u i r)) (u i) = _ at h
  simp only [descendingVandermonde_eq_orientation] at h
  rw [deriv_const_mul _ (hd (u i)), mul_assoc] at h
  exact (mul_left_cancel₀ (vandermondeOrientation_ne_zero n) h).symm

private theorem signedDualIndependentOperator_const_mul {n : ℕ} (a c : ℝ)
    (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    signedDualIndependentOperator a (fun y => c * f y) u =
      c * signedDualIndependentOperator a f u := by
  simp only [signedDualIndependentOperator, Finset.mul_sum, coordinateDeriv]
  apply Finset.sum_congr rfl
  intro i _
  change (u i)^2 * iteratedDeriv 2 (fun r => c * coordinateSlice f u i r) (u i) +
    signedDualScalarDrift a n * u i * iteratedDeriv 1 (fun r => c * coordinateSlice f u i r) (u i) = _
  simp only [iteratedDeriv_const_mul_field]
  ring

/-- The exact full-Vandermonde differential identity in (39). On a strict
signed chamber the Vandermonde is nonzero, so this is the Doob identity
after multiplication by that Vandermonde. -/
theorem signedDualIndependentOperator_mul_vandermonde {n : ℕ} (a : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (u : Fin n → ℝ) (hu : Function.Injective u) :
    signedDualIndependentOperator a (fun y => vandermonde y * f y) u =
      vandermonde u * (signedDualInteractionOperator a f u + signedDualVandermondeRate a n * f u) := by
  have h := signedDualIndependentOperator_mul_descending a hf u hu
  simp only [descendingVandermonde_eq_orientation, mul_assoc] at h
  rw [signedDualIndependentOperator_const_mul a (vandermondeOrientation n) (fun y =>
    vandermonde y * f y) u] at h
  exact mul_left_cancel₀ (vandermondeOrientation_ne_zero n) h

end LaguerrePolyaEvolutions
