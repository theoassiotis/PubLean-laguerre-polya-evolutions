module

public import LaguerreEvolution.Internal.BrownianQuadraticVariation
import Mathlib.Tactic

/-! Predictable weighted Brownian quadratic-variation errors and their actual L² limit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def weightedCenteredQuadraticSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range N, ξ i ω * centeredBrownianSquare B (t i) (t (i + 1)) ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

omit [IsProbabilityMeasure P] in
include hind in
set_option backward.isDefEq.respectTransparency false in
lemma predictable_centeredSquare_indep (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) :
    IndepFun ξ (centeredBrownianSquare B s t) P := by
  have h := (indepFun_of_filtered_measurable hξ (hind s t hst)).comp measurable_id
    (show Measurable (fun x : ℝ => x ^ 2 - ((t : ℝ) - s)) from
      (measurable_id.pow_const 2).sub measurable_const)
  simp only [Function.comp_def, id_eq] at h
  convert! h using 1

include hB hind in
lemma predictable_centeredSquare_memLp_two (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P) :
    MemLp (fun ω => ξ ω * centeredBrownianSquare B s t ω) 2 P :=
  indepFun_memLp_two_mul (predictable_centeredSquare_indep ℱ hind s t hst ξ hξ)
    hξ2 (centeredBrownianSquare_memLp_two hB s t)

include hB hind in
lemma predictable_centeredSquare_energy (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P) :
    (∫ ω, (ξ ω * centeredBrownianSquare B s t ω) ^ 2 ∂P) =
      2 * ((t : ℝ) - s) ^ 2 * ∫ ω, ξ ω ^ 2 ∂P := by
  rw [indepFun_integral_mul_sq (predictable_centeredSquare_indep ℱ hind s t hst ξ hξ)
    hξ2 (centeredBrownianSquare_memLp_two hB s t)]
  have he : (∫ ω, centeredBrownianSquare B s t ω ^ 2 ∂P) = 2 * ((t : ℝ) - s) ^ 2 :=
    brownian_centered_square_energy hB s t hst
  rw [he]
  ring

include hB hBa hind in
set_option backward.isDefEq.respectTransparency false in
lemma predictable_centeredSquare_condExp_zero (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P) :
    P[fun ω => ξ ω * centeredBrownianSquare B s t ω | ℱ s] =ᵐ[P] 0 := by
  have hp := condExp_mul_of_stronglyMeasurable_left hξ
    ((predictable_centeredSquare_memLp_two hB ℱ hind s t hst ξ hξ hξ2).integrable (by norm_num))
    ((centeredBrownianSquare_memLp_two hB s t).integrable (by norm_num))
  filter_upwards [hp, centeredBrownianSquare_condExp_zero hB ℱ hBa hind s t hst] with ω hpω hzω
  simp only [Pi.mul_apply, hzω, Pi.zero_apply, mul_zero] at hpω
  convert! hpω using 1

include hB hind in
lemma weightedCenteredQuadraticSum_memLp_two (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) :
    MemLp (weightedCenteredQuadraticSum B t ξ N) 2 P :=
  memLp_finsetSum _ (fun i _ => predictable_centeredSquare_memLp_two hB ℱ hind
    (t i) (t (i + 1)) (ht i.le_succ) (ξ i) (hξ i) (hξ2 i))

include hBa in
lemma weightedCenteredQuadraticSum_stronglyMeasurable (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (N : ℕ) :
    StronglyMeasurable[ℱ (t N)] (weightedCenteredQuadraticSum B t ξ N) := by
  have heq : weightedCenteredQuadraticSum B t ξ N =
      ∑ i ∈ Finset.range N, (ξ i) * centeredBrownianSquare B (t i) (t (i + 1)) := by
    funext ω
    simp only [weightedCenteredQuadraticSum, Finset.sum_apply, Pi.mul_apply]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  exact ((hξ i).mono (ℱ.mono (ht hin.le))).mul
    (((((hBa (t (i + 1))).mono (ℱ.mono (ht (Nat.succ_le_of_lt hin)))).sub
      ((hBa (t i)).mono (ℱ.mono (ht hin.le)))).pow 2).sub stronglyMeasurable_const)

include hB hBa hind in
lemma weightedCenteredQuadraticSum_energy (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) :
    (∫ ω, weightedCenteredQuadraticSum B t ξ N ω ^ 2 ∂P) =
      2 * ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P := by
  induction N with
  | zero => simp only [weightedCenteredQuadraticSum, Finset.sum_range_zero,
      zero_pow (by decide : 2 ≠ 0), integral_zero, mul_zero]
  | succ N ih =>
    have heq : weightedCenteredQuadraticSum B t ξ (N + 1) =
        weightedCenteredQuadraticSum B t ξ N +
          (fun ω => ξ N ω * centeredBrownianSquare B (t N) (t (N + 1)) ω) := by
      funext ω
      exact Finset.sum_range_succ ..
    rw [heq]
    simp only [Pi.add_apply]
    rw [integral_sq_add_of_condExp_zero (ℱ.le (t N))
      (weightedCenteredQuadraticSum_stronglyMeasurable ℱ hBa t ht ξ hξ N)
      (weightedCenteredQuadraticSum_memLp_two hB ℱ hind t ht ξ hξ hξ2 N)
      (predictable_centeredSquare_memLp_two hB ℱ hind _ _ (ht N.le_succ) (ξ N) (hξ N) (hξ2 N))
      (predictable_centeredSquare_condExp_zero hB ℱ hBa hind _ _ (ht N.le_succ) (ξ N) (hξ N) (hξ2 N)),
      ih, predictable_centeredSquare_energy hB ℱ hind _ _ (ht N.le_succ) (ξ N) (hξ N) (hξ2 N),
      Finset.sum_range_succ]
    ring

lemma integral_sq_le_of_ae_bound {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P)
    (C : ℝ) (hC : 0 ≤ C) (hξC : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ C) :
    (∫ ω, ξ ω ^ 2 ∂P) ≤ C ^ 2 := by
  have hle : ∀ᵐ ω ∂P, ξ ω ^ 2 ≤ C ^ 2 := by
    filter_upwards [hξC] with ω hω
    have hs := (sq_le_sq₀ (abs_nonneg (ξ ω)) hC).mpr hω
    simpa only [sq_abs] using hs
  have h := integral_mono_ae hξ2.integrable_sq (integrable_const (C ^ 2)) hle
  simpa only [integral_const, probReal_univ, one_smul] using h

include hB hBa hind in
lemma weightedCenteredQuadraticSum_energy_le (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (C : ℝ) (hC : 0 ≤ C) (hξC : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C) (N : ℕ) :
    (∫ ω, weightedCenteredQuadraticSum B t ξ N ω ^ 2 ∂P) ≤
      2 * C ^ 2 * ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 := by
  have hξ2 : ∀ i, MemLp (ξ i) 2 P := fun i =>
    MemLp.of_bound (((hξ i).mono (ℱ.le (t i))).aestronglyMeasurable) C (hξC i)
  rw [weightedCenteredQuadraticSum_energy hB ℱ hBa hind t ht ξ hξ hξ2 N]
  calc
    _ ≤ 2 * ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 * C ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (integral_sq_le_of_ae_bound (hξ2 i) C hC (hξC i)) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

include hB hBa hind in
lemma brownian_uniform_weighted_quadratic_error_le (T : ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ i))
    (C : ℝ) (hC : 0 ≤ C) (hξC : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C) :
    (∫ ω, weightedCenteredQuadraticSum B (uniformItoTime T n) ξ (n + 1) ω ^ 2 ∂P) ≤
      2 * C ^ 2 * (T : ℝ) ^ 2 / (n + 1) := by
  have h := weightedCenteredQuadraticSum_energy_le hB ℱ hBa hind (uniformItoTime T n)
    (uniformItoTime_mono T n) ξ hξ C hC hξC (n + 1)
  have hmesh : (∑ i ∈ Finset.range (n + 1),
      ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) ^ 2) =
        (T : ℝ) ^ 2 / (n + 1) := by
    simp only [uniformItoTime_next, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hmesh] at h
  simpa only [mul_div_assoc] using h

include hB hBa hind in
lemma brownian_uniform_weighted_quadratic_mean_square_tendsto (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (C : ℝ) (hC : 0 ≤ C) (hξC : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω,
      weightedCenteredQuadraticSum B (uniformItoTime T n) (ξ n) (n + 1) ω ^ 2 ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => brownian_uniform_weighted_quadratic_error_le hB ℱ hBa hind T n (ξ n) (hξ n) C hC (hξC n))
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

omit hB ℱ hBa hind [IsProbabilityMeasure P] in
lemma weightedCenteredQuadraticSum_eq_error (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) :
    weightedCenteredQuadraticSum B t ξ N = fun ω =>
      (∑ i ∈ Finset.range N, ξ i ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2) -
        ∑ i ∈ Finset.range N, ξ i ω * ((t (i + 1) : ℝ) - t i) := by
  funext ω
  simp only [weightedCenteredQuadraticSum, centeredBrownianSquare, mul_sub, Finset.sum_sub_distrib]

omit hB ℱ hBa hind [IsProbabilityMeasure P] in
lemma weightedCenteredQuadraticSum_one (t : ℕ → ℝ≥0) (N : ℕ) :
    weightedCenteredQuadraticSum B t (fun _ _ => 1) N = centeredQuadraticSum B t N := by
  funext ω
  simp only [weightedCenteredQuadraticSum, centeredQuadraticSum, one_mul]

end LaguerreGeneral.Internal
