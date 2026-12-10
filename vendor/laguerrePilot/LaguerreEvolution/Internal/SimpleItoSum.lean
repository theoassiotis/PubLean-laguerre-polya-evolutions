module

public import LaguerreEvolution.Internal.PredictableBrownianStep
import Mathlib.Tactic

/-! Finite predictable Brownian sums: L² isometry and a martingale on the
sampled filtration. Coefficients can be signed and need only belong to L². -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

def sampledFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (t : ℕ → ℝ≥0) (ht : Monotone t) : Filtration ℕ mΩ where
  seq n := ℱ (t n)
  mono' _ _ h := ℱ.mono (ht h)
  le' n := ℱ.le (t n)

noncomputable def simpleItoSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range n, ξ i ω * (B (t (i + 1)) ω - B (t i) ω)

lemma simpleItoSum_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) : simpleItoSum B t ξ 0 = 0 := by
  funext ω
  exact Finset.sum_range_zero _

lemma simpleItoSum_succ {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    simpleItoSum B t ξ (n + 1) ω = simpleItoSum B t ξ n ω +
      ξ n ω * (B (t (n + 1)) ω - B (t n) ω) := Finset.sum_range_succ ..

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoSum_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (hB : StronglyAdapted ℱ B)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) :
    StronglyAdapted (sampledFiltration ℱ t ht) (simpleItoSum B t ξ) := by
  intro n
  change StronglyMeasurable[ℱ (t n)] (fun ω => ∑ i ∈ Finset.range n, ξ i ω * (B (t (i + 1)) ω - B (t i) ω))
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  exact ((hξ i).mono (ℱ.mono (ht hin.le))).mul
    (((hB (t (i + 1))).mono (ℱ.mono (ht (Nat.succ_le_of_lt hin)))).sub
      ((hB (t i)).mono (ℱ.mono (ht hin.le))))

lemma simpleItoSum_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ i, Indep (MeasurableSpace.comap
      (fun ω => B (t (i + 1)) ω - B (t i) ω) inferInstance) (ℱ (t i)) P) (n : ℕ) :
    MemLp (simpleItoSum B t ξ n) 2 P := by
  exact memLp_finsetSum (Finset.range n) fun i _ =>
    predictable_brownian_step_memLp_two hB ℱ (t i) (t (i + 1)) (ξ i) (hξ i) (hξ2 i) (hind i)

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoSum_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ i, Indep (MeasurableSpace.comap
      (fun ω => B (t (i + 1)) ω - B (t i) ω) inferInstance) (ℱ (t i)) P) :
    Martingale (simpleItoSum B t ξ) (sampledFiltration ℱ t ht) P := by
  apply martingale_of_condExp_sub_eq_zero_nat
    (simpleItoSum_stronglyAdapted B ℱ hBadp t ht ξ hξ)
    (fun n => (simpleItoSum_memLp_two hB ℱ t ξ hξ hξ2 hind n).integrable (by norm_num))
  intro n
  have heq : simpleItoSum B t ξ (n + 1) - simpleItoSum B t ξ n =
      fun ω => ξ n ω * (B (t (n + 1)) ω - B (t n) ω) := by
    funext ω
    simp only [Pi.sub_apply, simpleItoSum_succ, add_sub_cancel_left]
  rw [heq]
  exact predictable_brownian_step_condExp_zero hB ℱ hBadp (t n) (t (n + 1))
    (ξ n) (hξ n) (hξ2 n) (hind n)

lemma simpleItoSum_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ i, Indep (MeasurableSpace.comap
      (fun ω => B (t (i + 1)) ω - B (t i) ω) inferInstance) (ℱ (t i)) P) (n : ℕ) :
    (∫ ω, (simpleItoSum B t ξ n ω) ^ 2 ∂P) =
      ∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) * ∫ ω, ξ i ω ^ 2 ∂P := by
  induction n with
  | zero => simp only [simpleItoSum_zero, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), integral_zero, Finset.sum_range_zero]
  | succ n ih =>
    simp only [simpleItoSum_succ, Finset.sum_range_succ]
    rw [integral_sq_add_of_condExp_zero (ℱ.le (t n))
      (simpleItoSum_stronglyAdapted B ℱ hBadp t ht ξ hξ n)
      (simpleItoSum_memLp_two hB ℱ t ξ hξ hξ2 hind n)
      (predictable_brownian_step_memLp_two hB ℱ (t n) (t (n + 1)) (ξ n) (hξ n) (hξ2 n) (hind n))
      (predictable_brownian_step_condExp_zero hB ℱ hBadp (t n) (t (n + 1))
        (ξ n) (hξ n) (hξ2 n) (hind n)), ih,
      predictable_brownian_step_isometry hB ℱ (t n) (t (n + 1)) (ht n.le_succ)
        (ξ n) (hξ n) (hξ2 n) (hind n)]

end LaguerreGeneral.Internal
