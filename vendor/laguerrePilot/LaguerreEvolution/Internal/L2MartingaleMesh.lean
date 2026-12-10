module

public import LaguerreEvolution.Internal.PredictableBrownianStep
import Mathlib.Tactic

/-! Actual finite-mesh energy identities for arbitrary real square-integrable martingales. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

set_option backward.isDefEq.respectTransparency false in
lemma martingale_increment_condExp_zero (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (s t : ℝ≥0) (hst : s ≤ t) :
    P[fun ω => M t ω - M s ω | ℱ s] =ᵐ[P] 0 := by
  have h := condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s)
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyMeasurable s)
    (hM.integrable s)] at h
  filter_upwards [h, hM.condExp_ae_eq hst] with ω hω hMω
  simp only [Pi.sub_apply] at hω
  change P[M t - M s | ℱ s] ω = 0
  rw [hω, hMω]
  exact sub_self _

lemma l2Martingale_increment_energy (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, (M t ω - M s ω) ^ 2 ∂P) = (∫ ω, M t ω ^ 2 ∂P) - ∫ ω, M s ω ^ 2 ∂P := by
  have h := integral_sq_add_of_condExp_zero (ℱ.le s) (hM.stronglyMeasurable s)
    (h2 s) ((h2 t).sub (h2 s)) (martingale_increment_condExp_zero ℱ M hM s t hst)
  simp only [Pi.sub_apply] at h
  have heq : (fun ω => (M s ω + (M t ω - M s ω)) ^ 2) = fun ω => M t ω ^ 2 := by
    funext ω
    congr 1
    ring
  rw [heq] at h
  linarith only [h]

lemma l2Martingale_increments_orthogonal (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P) (s t u v : ℝ≥0)
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    (∫ ω, (M t ω - M s ω) * (M v ω - M u ω) ∂P) = 0 := by
  exact integral_mul_eq_zero_of_condExp_zero (ℱ.le u)
    (((hM.stronglyMeasurable t).mono (ℱ.mono htu)).sub
      ((hM.stronglyMeasurable s).mono (ℱ.mono (hst.trans htu))))
    ((h2 t).sub (h2 s)) ((h2 v).sub (h2 u))
    (martingale_increment_condExp_zero ℱ M hM u v huv)

omit [IsProbabilityMeasure P] in
lemma l2Martingale_mesh_sum_integrable (M : ℝ≥0 → Ω → ℝ) (h2 : ∀ t, MemLp (M t) 2 P)
    (t : ℕ → ℝ≥0) (N : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range N, (M (t (i + 1)) ω - M (t i) ω) ^ 2) P :=
  integrable_finsetSum _ (fun i _ => ((h2 (t (i + 1))).sub (h2 (t i))).integrable_sq)

lemma l2Martingale_mesh_energy (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range N, (M (t (i + 1)) ω - M (t i) ω) ^ 2 ∂P) =
      (∫ ω, M (t N) ω ^ 2 ∂P) - ∫ ω, M (t 0) ω ^ 2 ∂P := by
  have hInt (i : ℕ) : Integrable (fun ω => (M (t (i + 1)) ω - M (t i) ω) ^ 2) P :=
    ((h2 (t (i + 1))).sub (h2 (t i))).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [l2Martingale_increment_energy ℱ M hM h2 _ _ (ht (Nat.le_succ _))]
  exact Finset.sum_range_sub (fun i => ∫ ω, M (t i) ω ^ 2 ∂P) N

lemma l2Martingale_mesh_energy_zero_initial (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (h0 : M (t 0) =ᵐ[P] 0) :
    (∫ ω, ∑ i ∈ Finset.range N, (M (t (i + 1)) ω - M (t i) ω) ^ 2 ∂P) =
      ∫ ω, M (t N) ω ^ 2 ∂P := by
  rw [l2Martingale_mesh_energy ℱ M hM h2 t ht N]
  have he : (∫ ω, M (t 0) ω ^ 2 ∂P) = 0 := by
    have hsq : (fun ω => M (t 0) ω ^ 2) =ᵐ[P] fun _ => 0 := by
      filter_upwards [h0] with ω hω
      simp only [Pi.zero_apply] at hω
      rw [hω, zero_pow (by decide : 2 ≠ 0)]
    simpa only [integral_zero] using integral_congr_ae hsq
  rw [he, sub_zero]

end LaguerreGeneral.Internal
