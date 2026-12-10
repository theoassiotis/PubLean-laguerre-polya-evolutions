module

public import LaguerreEvolution.Internal.GaussianFourthMoment
public import LaguerreEvolution.Internal.PredictableStepApproximation
import Mathlib.Tactic

/-! Actual finite-mesh mean-square errors for Brownian quadratic variation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def centeredBrownianSquare {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) : Ω → ℝ :=
  fun ω => (B t ω - B s ω) ^ 2 - ((t : ℝ) - s)

noncomputable def centeredQuadraticSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (N : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range N, centeredBrownianSquare B (t i) (t (i + 1)) ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)

include hB in
lemma centeredBrownianSquare_memLp_two (s t : ℝ≥0) : MemLp (centeredBrownianSquare B s t) 2 P :=
  (brownian_increment_square_memLp_two hB s t).sub (memLp_const _)

include hB in
lemma centeredQuadraticSum_memLp_two (t : ℕ → ℝ≥0) (N : ℕ) : MemLp (centeredQuadraticSum B t N) 2 P :=
  memLp_finsetSum _ (fun i _ => centeredBrownianSquare_memLp_two hB (t i) (t (i + 1)))

variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

include hB hBa hind in
lemma centeredBrownianSquare_condExp_zero (s t : ℝ≥0) (hst : s ≤ t) :
    P[centeredBrownianSquare B s t | ℱ s] =ᵐ[P] 0 := by
  have h := condExp_sub (brownian_increment_memLp_two hB s t).integrable_sq
    (integrable_const ((t : ℝ) - s)) (ℱ s)
  rw [condExp_const (ℱ.le s)] at h
  filter_upwards [h, brownian_increment_condExp_square hB ℱ hBa hind s t hst] with ω hω hsω
  change P[(fun ω => (B t ω - B s ω) ^ 2) - (fun _ => (t : ℝ) - s) | ℱ s] ω = 0
  simp only [Pi.sub_apply] at hω
  rw [hω, hsω]
  simp only [sub_self]

include hBa in
lemma centeredQuadraticSum_stronglyMeasurable (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    StronglyMeasurable[ℱ (t N)] (centeredQuadraticSum B t N) := by
  have heq : centeredQuadraticSum B t N = ∑ i ∈ Finset.range N, centeredBrownianSquare B (t i) (t (i + 1)) := by
    funext ω
    simp only [centeredQuadraticSum, Finset.sum_apply]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro i hi
  have hin : i < N := Finset.mem_range.mp hi
  exact ((((hBa (t (i + 1))).mono (ℱ.mono (ht (Nat.succ_le_of_lt hin)))).sub
    ((hBa (t i)).mono (ℱ.mono (ht hin.le)))).pow 2).sub stronglyMeasurable_const

include hB hBa hind in
lemma centeredQuadraticSum_energy (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    (∫ ω, centeredQuadraticSum B t N ω ^ 2 ∂P) =
      2 * ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 := by
  induction N with
  | zero => simp only [centeredQuadraticSum, Finset.sum_range_zero, zero_pow (by decide : 2 ≠ 0), integral_zero, mul_zero]
  | succ N ih =>
    have heq : centeredQuadraticSum B t (N + 1) =
        centeredQuadraticSum B t N + centeredBrownianSquare B (t N) (t (N + 1)) := by
      funext ω
      exact Finset.sum_range_succ ..
    rw [heq]
    simp only [Pi.add_apply]
    have h := integral_sq_add_of_condExp_zero (ℱ.le (t N))
      (centeredQuadraticSum_stronglyMeasurable ℱ hBa t ht N)
      (centeredQuadraticSum_memLp_two hB t N)
      (centeredBrownianSquare_memLp_two hB (t N) (t (N + 1)))
      (centeredBrownianSquare_condExp_zero hB ℱ hBa hind _ _ (ht N.le_succ))
    have hc : (∫ ω, centeredBrownianSquare B (t N) (t (N + 1)) ω ^ 2 ∂P) =
        2 * ((t (N + 1) : ℝ) - t N) ^ 2 :=
      brownian_centered_square_energy hB _ _ (ht N.le_succ)
    rw [h, ih, hc, Finset.sum_range_succ]
    ring

omit hB ℱ hBa hind [IsProbabilityMeasure P] in
lemma centeredQuadraticSum_eq_error (t : ℕ → ℝ≥0) (N : ℕ) :
    centeredQuadraticSum B t N = fun ω => brownianQuadraticSum B t N ω - ((t N : ℝ) - t 0) := by
  funext ω
  simp only [centeredQuadraticSum, centeredBrownianSquare, brownianQuadraticSum]
  rw [Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun i => (t i : ℝ)) N
  exact congrArg (fun z => (∑ i ∈ Finset.range N, (B (t (i + 1)) ω - B (t i) ω) ^ 2) - z) h

include hB hBa hind in
lemma brownianQuadraticSum_error_energy (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    (∫ ω, (brownianQuadraticSum B t N ω - ((t N : ℝ) - t 0)) ^ 2 ∂P) =
      2 * ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 := by
  have h := centeredQuadraticSum_energy hB ℱ hBa hind t ht N
  rw [centeredQuadraticSum_eq_error] at h
  exact h

include hB hBa hind in
lemma brownian_uniform_quadratic_error (T : ℝ≥0) (n : ℕ) :
    (∫ ω, (brownianQuadraticSum B (uniformItoTime T n) (n + 1) ω - (T : ℝ)) ^ 2 ∂P) =
      2 * (T : ℝ) ^ 2 / (n + 1) := by
  have h := brownianQuadraticSum_error_energy hB ℱ hBa hind
    (uniformItoTime T n) (uniformItoTime_mono T n) (n + 1)
  simp only [uniformItoTime_zero, uniformItoTime_last, NNReal.coe_zero, sub_zero] at h
  rw [h]
  simp only [uniformItoTime_next, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

include hB hBa hind in
lemma brownian_uniform_quadratic_mean_square_tendsto (T : ℝ≥0) :
    Tendsto (fun n => ∫ ω, (brownianQuadraticSum B (uniformItoTime T n) (n + 1) ω - (T : ℝ)) ^ 2 ∂P)
      atTop (nhds 0) := by
  simp only [brownian_uniform_quadratic_error hB ℱ hBa hind]
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

end LaguerreGeneral.Internal
