module

public import LaguerreEvolution.Internal.FiniteQuadraticComparison
import Mathlib.Tactic

/-! Actual dimension-free L¹ bounds for finite products and bilinear errors. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma finite_abs_product_sum_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 P) (hB : ∀ i, MemLp (B i) 2 P) (N : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range N, |A i ω * B i ω|) P := by
  apply integrable_finsetSum
  intro i _
  simpa only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs] using ((hA i).integrable_mul (hB i)).norm

set_option backward.isDefEq.respectTransparency false in
lemma finite_abs_product_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 P) (hB : ∀ i, MemLp (B i) 2 P) (N : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range N, |A i ω * B i ω| ∂P) ≤
      Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, A i ω ^ 2 ∂P) *
        Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, B i ω ^ 2 ∂P) := by
  rw [integral_finsetSum _ (fun i _ => by
      simpa only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs] using ((hA i).integrable_mul (hB i)).norm),
    integral_finsetSum _ (fun i _ => (hA i).integrable_sq),
    integral_finsetSum _ (fun i _ => (hB i).integrable_sq)]
  calc
    _ ≤ ∑ i ∈ Finset.range N, Real.sqrt (∫ ω, A i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B i ω ^ 2 ∂P) :=
      Finset.sum_le_sum fun i _ => real_integral_abs_mul_le_sqrt (hA i) (hB i)
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
      (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun _ => integral_nonneg (fun _ => sq_nonneg _))

set_option backward.isDefEq.respectTransparency false in
lemma finite_bilinear_error_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B C D : ℕ → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 P) (hB : ∀ i, MemLp (B i) 2 P)
    (hC : ∀ i, MemLp (C i) 2 P) (hD : ∀ i, MemLp (D i) 2 P) (N : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range N, |A i ω * B i ω - C i ω * D i ω|) P := by
  apply integrable_finsetSum
  intro i _
  simpa only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs] using
    (((hA i).integrable_mul (hB i)).sub ((hC i).integrable_mul (hD i))).norm

set_option backward.isDefEq.respectTransparency false in
lemma finite_bilinear_error_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B C D : ℕ → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 P) (hB : ∀ i, MemLp (B i) 2 P)
    (hC : ∀ i, MemLp (C i) 2 P) (hD : ∀ i, MemLp (D i) 2 P) (N : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range N, |A i ω * B i ω - C i ω * D i ω| ∂P) ≤
      Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, (A i ω - C i ω) ^ 2 ∂P) *
        Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, B i ω ^ 2 ∂P) +
      Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, C i ω ^ 2 ∂P) *
        Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, (B i ω - D i ω) ^ 2 ∂P) := by
  have hAC (i) : MemLp (fun ω => A i ω - C i ω) 2 P := (hA i).sub (hC i)
  have hBD (i) : MemLp (fun ω => B i ω - D i ω) 2 P := (hB i).sub (hD i)
  have hi₁ := finite_abs_product_sum_integrable _ B hAC hB N
  have hi₂ := finite_abs_product_sum_integrable C _ hC hBD N
  calc
    _ ≤ ∫ ω, (∑ i ∈ Finset.range N, |(A i ω - C i ω) * B i ω|) +
        ∑ i ∈ Finset.range N, |C i ω * (B i ω - D i ω)| ∂P := by
      apply integral_mono_ae (finite_bilinear_error_integrable A B C D hA hB hC hD N) (hi₁.add hi₂)
      exact Filter.Eventually.of_forall fun ω => by
        change (∑ i ∈ Finset.range N, |A i ω * B i ω - C i ω * D i ω|) ≤
          (∑ i ∈ Finset.range N, |(A i ω - C i ω) * B i ω|) +
            ∑ i ∈ Finset.range N, |C i ω * (B i ω - D i ω)|
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have he : A i ω * B i ω - C i ω * D i ω =
            (A i ω - C i ω) * B i ω + C i ω * (B i ω - D i ω) := by ring
        rw [he]
        exact abs_add_le _ _
    _ = (∫ ω, ∑ i ∈ Finset.range N, |(A i ω - C i ω) * B i ω| ∂P) +
        ∫ ω, ∑ i ∈ Finset.range N, |C i ω * (B i ω - D i ω)| ∂P := integral_add hi₁ hi₂
    _ ≤ _ := add_le_add (finite_abs_product_integral_le _ B hAC hB N)
      (finite_abs_product_integral_le C _ hC hBD N)

end LaguerreGeneral.Internal
