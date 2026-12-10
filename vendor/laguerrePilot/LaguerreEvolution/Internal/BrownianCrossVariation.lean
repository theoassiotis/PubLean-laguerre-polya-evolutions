module

public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit
public import LaguerreEvolution.Internal.WeightedBrownianQuadraticVariation
import Mathlib.Tactic

/-! Actual weighted cross-variation estimates for two independent filtered Brownian drivers.
Joint independence of the increment pair from the supplied past is explicit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def crossBrownianIncrement {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (s t : ℝ≥0) : Ω → ℝ := fun ω => (B t ω - B s ω) * (C t ω - C s ω)

noncomputable def weightedBrownianCrossSum {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range N, ξ i ω * crossBrownianIncrement B C (t i) (t (i + 1)) ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B C : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted ℱ C)
variable (hcross : ∀ s t, s ≤ t → IndepFun (fun ω => B t ω - B s ω) (fun ω => C t ω - C s ω) P)
variable (hjoint : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => (B t ω - B s ω, C t ω - C s ω)) inferInstance) (ℱ s) P)

omit [IsProbabilityMeasure P] in
include hB hC hcross in
lemma crossBrownianIncrement_memLp_two (s t : ℝ≥0) (hst : s ≤ t) :
    MemLp (crossBrownianIncrement B C s t) 2 P :=
  indepFun_memLp_two_mul (hcross s t hst) (brownian_increment_memLp_two hB s t)
    (brownian_increment_memLp_two hC s t)

omit [IsProbabilityMeasure P] in
include hB hC hcross in
lemma crossBrownianIncrement_integral_zero (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, crossBrownianIncrement B C s t ω ∂P) = 0 := by
  have h := (hcross s t hst).integral_mul_eq_mul_integral
    ((brownian_increment_memLp_two hB s t).aestronglyMeasurable)
    ((brownian_increment_memLp_two hC s t).aestronglyMeasurable)
  rw [brownian_increment_integral hB s t, brownian_increment_integral hC s t, zero_mul] at h
  exact h

omit [IsProbabilityMeasure P] in
include hB hC hcross in
lemma crossBrownianIncrement_energy (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, crossBrownianIncrement B C s t ω ^ 2 ∂P) = ((t : ℝ) - s) ^ 2 := by
  change (∫ ω, ((B t ω - B s ω) * (C t ω - C s ω)) ^ 2 ∂P) = _
  rw [indepFun_integral_mul_sq (hcross s t hst) (brownian_increment_memLp_two hB s t)
    (brownian_increment_memLp_two hC s t), brownian_increment_integral_sq hB s t hst,
    brownian_increment_integral_sq hC s t hst, pow_two]

omit [IsProbabilityMeasure P] in
include hjoint in
lemma crossBrownianIncrement_indep_past (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (crossBrownianIncrement B C s t) inferInstance) (ℱ s) P := by
  have hm : StronglyMeasurable[
      MeasurableSpace.comap (fun ω => (B t ω - B s ω, C t ω - C s ω)) inferInstance]
      (crossBrownianIncrement B C s t) :=
    ((measurable_fst.mul measurable_snd).comp (comap_measurable _)).stronglyMeasurable
  exact indep_of_indep_of_le_left (hjoint s t hst) hm.measurable.comap_le

include hB hC hBa hCa hcross hjoint in
lemma crossBrownianIncrement_condExp_zero (s t : ℝ≥0) (hst : s ≤ t) :
    P[crossBrownianIncrement B C s t | ℱ s] =ᵐ[P] 0 := by
  have hm : StronglyMeasurable (crossBrownianIncrement B C s t) :=
    (((hBa t).mono (ℱ.le t)).sub ((hBa s).mono (ℱ.le s))).mul
      (((hCa t).mono (ℱ.le t)).sub ((hCa s).mono (ℱ.le s)))
  have h := condExp_indep_eq hm.measurable.comap_le (ℱ.le s)
    (comap_measurable (crossBrownianIncrement B C s t)).stronglyMeasurable
    (crossBrownianIncrement_indep_past ℱ hjoint s t hst)
  rw [crossBrownianIncrement_integral_zero hB hC hcross s t hst] at h
  exact h

omit [IsProbabilityMeasure P] in
include hB hC hcross hjoint in
lemma predictable_crossBrownian_memLp_two (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P) :
    MemLp (fun ω => ξ ω * crossBrownianIncrement B C s t ω) 2 P :=
  indepFun_memLp_two_mul (indepFun_of_filtered_measurable hξ
    (crossBrownianIncrement_indep_past ℱ hjoint s t hst)) hξ2
    (crossBrownianIncrement_memLp_two hB hC hcross s t hst)

omit [IsProbabilityMeasure P] in
include hB hC hcross hjoint in
lemma predictable_crossBrownian_energy (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P) :
    (∫ ω, (ξ ω * crossBrownianIncrement B C s t ω) ^ 2 ∂P) =
      ((t : ℝ) - s) ^ 2 * ∫ ω, ξ ω ^ 2 ∂P := by
  rw [indepFun_integral_mul_sq (indepFun_of_filtered_measurable hξ
    (crossBrownianIncrement_indep_past ℱ hjoint s t hst)) hξ2
    (crossBrownianIncrement_memLp_two hB hC hcross s t hst),
    crossBrownianIncrement_energy hB hC hcross s t hst, mul_comm]

include hB hC hBa hCa hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
lemma predictable_crossBrownian_condExp_zero (s t : ℝ≥0) (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ2 : MemLp ξ 2 P) :
    P[fun ω => ξ ω * crossBrownianIncrement B C s t ω | ℱ s] =ᵐ[P] 0 := by
  have hp := condExp_mul_of_stronglyMeasurable_left hξ
    ((predictable_crossBrownian_memLp_two hB hC ℱ hcross hjoint s t hst ξ hξ hξ2).integrable (by norm_num))
    ((crossBrownianIncrement_memLp_two hB hC hcross s t hst).integrable (by norm_num))
  filter_upwards [hp, crossBrownianIncrement_condExp_zero hB hC ℱ hBa hCa hcross hjoint s t hst]
    with ω hpω hzω
  simp only [Pi.mul_apply, hzω, Pi.zero_apply, mul_zero] at hpω
  convert! hpω using 1

omit [IsProbabilityMeasure P] in
include hB hC hcross hjoint in
lemma weightedBrownianCrossSum_memLp_two (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) : MemLp (weightedBrownianCrossSum B C t ξ N) 2 P :=
  memLp_finsetSum _ (fun i _ => predictable_crossBrownian_memLp_two hB hC ℱ hcross hjoint
    (t i) (t (i + 1)) (ht i.le_succ) (ξ i) (hξ i) (hξ2 i))

include hBa hCa in
lemma weightedBrownianCrossSum_stronglyMeasurable (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (N : ℕ) :
    StronglyMeasurable[ℱ (t N)] (weightedBrownianCrossSum B C t ξ N) := by
  have heq : weightedBrownianCrossSum B C t ξ N =
      ∑ i ∈ Finset.range N, (ξ i) * crossBrownianIncrement B C (t i) (t (i + 1)) := by
    funext ω
    simp only [weightedBrownianCrossSum, Finset.sum_apply, Pi.mul_apply]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  exact ((hξ i).mono (ℱ.mono (ht hin.le))).mul
    ((((hBa (t (i + 1))).mono (ℱ.mono (ht (Nat.succ_le_of_lt hin)))).sub
      ((hBa (t i)).mono (ℱ.mono (ht hin.le)))).mul
        (((hCa (t (i + 1))).mono (ℱ.mono (ht (Nat.succ_le_of_lt hin)))).sub
          ((hCa (t i)).mono (ℱ.mono (ht hin.le)))))

include hB hC hBa hCa hcross hjoint in
lemma weightedBrownianCrossSum_energy (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) :
    (∫ ω, weightedBrownianCrossSum B C t ξ N ω ^ 2 ∂P) =
      ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P := by
  induction N with
  | zero => simp only [weightedBrownianCrossSum, Finset.sum_range_zero,
      zero_pow (by decide : 2 ≠ 0), integral_zero]
  | succ N ih =>
    have heq : weightedBrownianCrossSum B C t ξ (N + 1) =
        weightedBrownianCrossSum B C t ξ N +
          (fun ω => ξ N ω * crossBrownianIncrement B C (t N) (t (N + 1)) ω) := by
      funext ω
      exact Finset.sum_range_succ ..
    rw [heq]
    simp only [Pi.add_apply]
    rw [integral_sq_add_of_condExp_zero (ℱ.le (t N))
      (weightedBrownianCrossSum_stronglyMeasurable ℱ hBa hCa t ht ξ hξ N)
      (weightedBrownianCrossSum_memLp_two hB hC ℱ hcross hjoint t ht ξ hξ hξ2 N)
      (predictable_crossBrownian_memLp_two hB hC ℱ hcross hjoint _ _ (ht N.le_succ) (ξ N) (hξ N) (hξ2 N))
      (predictable_crossBrownian_condExp_zero hB hC ℱ hBa hCa hcross hjoint _ _ (ht N.le_succ) (ξ N) (hξ N) (hξ2 N)),
      ih, predictable_crossBrownian_energy hB hC ℱ hcross hjoint _ _ (ht N.le_succ) (ξ N) (hξ N) (hξ2 N),
      Finset.sum_range_succ]

include hB hC hBa hCa hcross hjoint in
lemma weightedBrownianCrossSum_energy_le (t : ℕ → ℝ≥0) (ht : Monotone t)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ A) (N : ℕ) :
    (∫ ω, weightedBrownianCrossSum B C t ξ N ω ^ 2 ∂P) ≤
      A ^ 2 * ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 := by
  have hξ2 : ∀ i, MemLp (ξ i) 2 P := fun i =>
    MemLp.of_bound (((hξ i).mono (ℱ.le (t i))).aestronglyMeasurable) A (hξA i)
  rw [weightedBrownianCrossSum_energy hB hC ℱ hBa hCa hcross hjoint t ht ξ hξ hξ2 N]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((t (i + 1) : ℝ) - t i) ^ 2 * A ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (integral_sq_le_of_ae_bound (hξ2 i) A hA (hξA i)) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

include hB hC hBa hCa hcross hjoint in
lemma brownian_uniform_weighted_cross_error_le (T : ℝ≥0) (n : ℕ)
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ A) :
    (∫ ω, weightedBrownianCrossSum B C (uniformItoTime T n) ξ (n + 1) ω ^ 2 ∂P) ≤
      A ^ 2 * (T : ℝ) ^ 2 / (n + 1) := by
  have h := weightedBrownianCrossSum_energy_le hB hC ℱ hBa hCa hcross hjoint
    (uniformItoTime T n) (uniformItoTime_mono T n) ξ hξ A hA hξA (n + 1)
  have hmesh : (∑ i ∈ Finset.range (n + 1),
      ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) ^ 2) = (T : ℝ) ^ 2 / (n + 1) := by
    simp only [uniformItoTime_next, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hmesh] at h
  simpa only [mul_div_assoc] using h

include hB hC hBa hCa hcross hjoint in
lemma brownian_uniform_weighted_cross_mean_square_tendsto (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ A) :
    Tendsto (fun n => ∫ ω,
      weightedBrownianCrossSum B C (uniformItoTime T n) (ξ n) (n + 1) ω ^ 2 ∂P) atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => brownian_uniform_weighted_cross_error_le hB hC ℱ hBa hCa hcross hjoint T n
      (ξ n) (hξ n) A hA (hξA n))
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

include hB hC hBa hCa hcross hjoint in
lemma brownian_uniform_cross_energy (T : ℝ≥0) (n : ℕ) :
    (∫ ω, weightedBrownianCrossSum B C (uniformItoTime T n) (fun _ _ => 1) (n + 1) ω ^ 2 ∂P) =
      (T : ℝ) ^ 2 / (n + 1) := by
  rw [weightedBrownianCrossSum_energy hB hC ℱ hBa hCa hcross hjoint
    (uniformItoTime T n) (uniformItoTime_mono T n) (fun _ _ => 1)
    (fun _ => stronglyMeasurable_const) (fun _ => memLp_const 1) (n + 1)]
  simp only [one_pow, integral_const, probReal_univ, one_smul, mul_one,
    uniformItoTime_next, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

include hB hC hBa hCa hcross hjoint in
lemma brownian_uniform_weighted_cross_tendstoInMeasure (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i))
    (A : ℝ) (hA : 0 ≤ A) (hξA : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ A) :
    TendstoInMeasure P (fun n => weightedBrownianCrossSum B C (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  apply real_tendstoInMeasure_of_mean_square_tendsto _ _
  · intro n
    have hξ2 : ∀ i, MemLp (ξ n i) 2 P := fun i =>
      MemLp.of_bound (((hξ n i).mono (ℱ.le _)).aestronglyMeasurable) A (hξA n i)
    simpa only [sub_zero] using weightedBrownianCrossSum_memLp_two hB hC ℱ hcross hjoint
      (uniformItoTime T n) (uniformItoTime_mono T n) (ξ n) (hξ n) hξ2 (n + 1)
  · simpa only [sub_zero] using brownian_uniform_weighted_cross_mean_square_tendsto
      hB hC ℱ hBa hCa hcross hjoint T ξ hξ A hA hξA

end LaguerreGeneral.Internal
