module

public import InterlacingDiffusions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Instances.Matrix

/-! Integration of the Vandermonde determinant over its coordinate box.
The measure throughout is the ordinary finite product of real Lebesgue measures. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace InterlacingDiffusions

private theorem det_rows_expansion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

theorem continuous_vandermonde {n : ℕ} :
    Continuous (vandermonde : (Fin n → ℝ) → ℝ) := by
  unfold vandermonde
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j => (continuous_apply i).pow j.val

theorem integrableOn_vandermonde_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IntegrableOn (fun y => vandermonde y) (fibre x) volume :=
  continuous_vandermonde.continuousOn.integrableOn_compact isCompact_Icc

private theorem integral_prod_pow_Icc {n : ℕ} (a b : Fin n → ℝ) (k : Fin n → ℕ) :
    (∫ y in Set.Icc a b, ∏ i, (y i) ^ (k i)) =
      ∏ i, ∫ t in Set.Icc (a i) (b i), t ^ (k i) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i t => t ^ (k i))

set_option backward.isDefEq.respectTransparency false in
/-- Integrate the determinant row by row over the actual Lebesgue box. -/
theorem integral_vandermonde_fibre_eq_det {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ i, lower x i ≤ upper x i) :
    (∫ y in fibre x, vandermonde y) = (integratedPowers x).det := by
  have hpow (i : Fin n) (j : Fin n) :
      (∫ t in Set.Icc (lower x i) (upper x i), t ^ j.val) = integratedPowers x i j := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hx i),
      integral_pow]
    rfl
  have hterm (σ : Equiv.Perm (Fin n)) :
      IntegrableOn (fun y : Fin n → ℝ =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (y i) ^ (σ i).val) (fibre x) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    fun_prop
  unfold integratedPowers at hpow ⊢
  simp_rw [vandermonde, det_rows_expansion, Matrix.vandermonde_apply]
  rw [integral_finsetSum _ (fun σ _ => hterm σ)]
  simp_rw [integral_const_mul, fibre, integral_prod_pow_Icc]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  exact Finset.prod_congr rfl fun i _ => hpow i (σ i)

end InterlacingDiffusions
