module

public import LaguerreEvolution.Internal.PredictableTruncation
public import LaguerreEvolution.Internal.RealL2ConditionalExpectation
public import LaguerreEvolution.Internal.ItoRepresentationCompatibility
import Mathlib.Tactic

/-! Completed finite-time Itô values and an adapted martingale representative.
All inputs lie in the actual predictable-simple L² closure; the filtered
Brownian driver is given. A common continuous version is not asserted here. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma predictableIntervalTruncate_increment {ℱ : Filtration ℝ≥0 mΩ}
    (t : ℝ≥0) (q : PredictableInterval ℱ P) :
    (fun ω => (predictableIntervalTruncate t q).coefficient ω *
      (B (predictableIntervalTruncate t q).stop ω - B (predictableIntervalTruncate t q).start ω)) =
      brownianIntervalIntegral B q.start q.stop q.coefficient t := by
  funext ω
  change q.coefficient ω * (B (max q.start (min t q.stop)) ω - B q.start ω) =
    q.coefficient ω * (B (min t q.stop) ω - B (min t q.start) ω)
  by_cases ha : q.start ≤ t
  · rw [max_eq_right (le_min ha q.ordered), min_eq_right ha]
  · have ht : t ≤ q.start := le_of_not_ge ha
    simp only [min_eq_left (ht.trans q.ordered), max_eq_left ht, min_eq_left ht, sub_self, mul_zero]

noncomputable def itoL2Value
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (t : ℝ≥0) : predictableL2Closure ℱ P →L[ℝ] (Ω →₂[P] ℝ) :=
  (itoTerminalIsometry hB ℱ hBadp hind).toContinuousLinearMap.comp (predictableL2Truncate ℱ P t)

variable (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

lemma itoL2Value_on_finite (t : ℝ≥0) (x : PredictableInterval ℱ P →₀ ℝ) :
    itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P x) =
      intervalIntegralCombination hB ℱ hind (intervalTruncateCombination ℱ P t x) := by
  change itoTerminalIsometry hB ℱ hBadp hind
    (predictableL2Truncate ℱ P t (intervalInputInClosure ℱ P x)) = _
  rw [predictableL2Truncate_on_finite, itoTerminalIsometry_on_finite]

lemma itoL2Value_on_elementary_coeFn (t : ℝ≥0) (q : PredictableInterval ℱ P) :
    (itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P (Finsupp.single q 1)) : Ω → ℝ) =ᵐ[P]
      brownianIntervalIntegral B q.start q.stop q.coefficient t := by
  rw [itoL2Value_on_finite]
  simp only [intervalTruncateCombination, intervalIntegralCombination,
    Finsupp.linearCombination_single, one_smul]
  have h := (predictable_brownian_step_memLp_two hB ℱ
    (predictableIntervalTruncate t q).start (predictableIntervalTruncate t q).stop
    (predictableIntervalTruncate t q).coefficient (predictableIntervalTruncate t q).measurable
    (predictableIntervalTruncate t q).squareIntegrable
    (hind _ _ (predictableIntervalTruncate t q).ordered)).coeFn_toLp
  exact h.trans (Filter.Eventually.of_forall fun ω =>
    congrFun (predictableIntervalTruncate_increment (B := B) t q) ω)

include hB hBadp hind in
lemma brownianIntervalIntegral_condExp_terminal (t : ℝ≥0) (q : PredictableInterval ℱ P) :
    P[(fun ω => q.coefficient ω * (B q.stop ω - B q.start ω)) | ℱ t] =ᵐ[P]
      brownianIntervalIntegral B q.start q.stop q.coefficient t := by
  have h := (brownianIntervalIntegral_martingale hB ℱ hBadp q.start q.stop q.ordered
    q.coefficient q.measurable q.squareIntegrable hind).condExp_ae_eq (le_max_left t q.stop)
  have heq : brownianIntervalIntegral B q.start q.stop q.coefficient (max t q.stop) =
      (fun ω => q.coefficient ω * (B q.stop ω - B q.start ω)) := by
    funext ω
    simp only [brownianIntervalIntegral, min_eq_right (le_max_right t q.stop),
      min_eq_right (q.ordered.trans (le_max_right t q.stop))]
  rw [heq] at h
  exact h

lemma itoL2Value_condExp_terminal_elementary (t : ℝ≥0) (q : PredictableInterval ℱ P) :
    realL2ConditionalExpectation (ℱ.le t)
        (itoTerminalIsometry hB ℱ hBadp hind (intervalInputInClosure ℱ P (Finsupp.single q 1))) =
      itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P (Finsupp.single q 1)) := by
  apply Lp.ext
  rw [itoTerminalIsometry_on_elementary]
  exact (realL2ConditionalExpectation_coeFn (ℱ.le t)
      (predictableIntervalIntegralLp hB ℱ hind q)).trans
    ((condExp_congr_ae (predictable_brownian_step_memLp_two hB ℱ q.start q.stop q.coefficient
      q.measurable q.squareIntegrable (hind _ _ q.ordered)).coeFn_toLp).trans
      ((brownianIntervalIntegral_condExp_terminal hB ℱ hBadp hind t q).trans
        (itoL2Value_on_elementary_coeFn hB ℱ hBadp hind t q).symm))

lemma itoL2Value_condExp_terminal (t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    realL2ConditionalExpectation (ℱ.le t) (itoTerminalIsometry hB ℱ hBadp hind H) =
      itoL2Value hB ℱ hBadp hind t H := by
  refine (intervalInputInClosure_denseRange ℱ P).induction_on H
    (isClosed_eq
      ((realL2ConditionalExpectation (ℱ.le t)).continuous.comp
        (itoTerminalIsometry hB ℱ hBadp hind).continuous)
      (itoL2Value hB ℱ hBadp hind t).continuous) ?_
  intro x
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q c =>
    have hsingle : Finsupp.single q c = c • Finsupp.single q (1 : ℝ) := by simp
    rw [hsingle]
    simp only [map_smul, itoL2Value_condExp_terminal_elementary hB ℱ hBadp hind t q]

lemma itoL2Value_zero (H : predictableL2Closure ℱ P) :
    itoL2Value hB ℱ hBadp hind 0 H = 0 := by
  change itoTerminalIsometry hB ℱ hBadp hind (predictableL2Truncate ℱ P 0 H) = 0
  rw [predictableL2Truncate_zero, map_zero]

lemma itoL2Value_norm_le (t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    ‖itoL2Value hB ℱ hBadp hind t H‖ ≤ ‖H‖ :=
  (itoTerminalIsometry_norm hB ℱ hBadp hind (predictableL2Truncate ℱ P t H)).le.trans
    (predictableL2Truncate_norm_le ℱ P t H)

lemma itoL2Value_norm_sub_le (t : ℝ≥0) (H K : predictableL2Closure ℱ P) :
    ‖itoL2Value hB ℱ hBadp hind t H - itoL2Value hB ℱ hBadp hind t K‖ ≤ ‖H - K‖ := by
  rw [← map_sub]
  exact itoL2Value_norm_le hB ℱ hBadp hind t (H - K)

lemma itoL2Value_retruncate (s t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    itoL2Value hB ℱ hBadp hind s (predictableL2Truncate ℱ P t H) =
      itoL2Value hB ℱ hBadp hind (min s t) H := by
  change itoTerminalIsometry hB ℱ hBadp hind
      (predictableL2Truncate ℱ P s (predictableL2Truncate ℱ P t H)) = _
  rw [predictableL2Truncate_min]
  rfl

lemma itoL2Value_condExp (s t : ℝ≥0) (hst : s ≤ t) (H : predictableL2Closure ℱ P) :
    realL2ConditionalExpectation (ℱ.le s) (itoL2Value hB ℱ hBadp hind t H) =
      itoL2Value hB ℱ hBadp hind s H := by
  change realL2ConditionalExpectation (ℱ.le s)
      (itoTerminalIsometry hB ℱ hBadp hind (predictableL2Truncate ℱ P t H)) = _
  rw [itoL2Value_condExp_terminal, itoL2Value_retruncate, min_eq_left hst]

lemma itoL2Value_tendsto {α : Type*} (t : ℝ≥0) (l : Filter α)
    (u : α → predictableL2Closure ℱ P) (H : predictableL2Closure ℱ P)
    (hu : Filter.Tendsto u l (nhds H)) :
    Filter.Tendsto (fun a => itoL2Value hB ℱ hBadp hind t (u a)) l
      (nhds (itoL2Value hB ℱ hBadp hind t H)) :=
  ((itoL2Value hB ℱ hBadp hind t).continuous.tendsto H).comp hu

noncomputable def itoL2Process (H : predictableL2Closure ℱ P) (t : ℝ≥0) : Ω → ℝ :=
  P[itoTerminalIsometry hB ℱ hBadp hind H | ℱ t]

lemma itoL2Process_ae_eq_value (H : predictableL2Closure ℱ P) (t : ℝ≥0) :
    itoL2Process hB ℱ hBadp hind H t =ᵐ[P] itoL2Value hB ℱ hBadp hind t H := by
  have h := realL2ConditionalExpectation_coeFn (ℱ.le t)
    (itoTerminalIsometry hB ℱ hBadp hind H)
  rw [itoL2Value_condExp_terminal] at h
  exact h.symm

lemma itoL2Process_add (H K : predictableL2Closure ℱ P) (t : ℝ≥0) :
    itoL2Process hB ℱ hBadp hind (H + K) t =ᵐ[P]
      itoL2Process hB ℱ hBadp hind H t + itoL2Process hB ℱ hBadp hind K t := by
  have h := itoL2Process_ae_eq_value hB ℱ hBadp hind (H + K) t
  rw [map_add] at h
  exact h.trans ((Lp.coeFn_add _ _).trans
    ((itoL2Process_ae_eq_value hB ℱ hBadp hind H t).symm.add
      (itoL2Process_ae_eq_value hB ℱ hBadp hind K t).symm))

lemma itoL2Process_smul (c : ℝ) (H : predictableL2Closure ℱ P) (t : ℝ≥0) :
    itoL2Process hB ℱ hBadp hind (c • H) t =ᵐ[P]
      c • itoL2Process hB ℱ hBadp hind H t := by
  have h := itoL2Process_ae_eq_value hB ℱ hBadp hind (c • H) t
  rw [map_smul] at h
  exact h.trans ((Lp.coeFn_smul c _).trans
    ((itoL2Process_ae_eq_value hB ℱ hBadp hind H t).symm.const_smul c))

lemma itoL2Process_stronglyAdapted (H : predictableL2Closure ℱ P) :
    StronglyAdapted ℱ (itoL2Process hB ℱ hBadp hind H) :=
  fun _ => stronglyMeasurable_condExp

lemma itoL2Process_memLp_two (H : predictableL2Closure ℱ P) (t : ℝ≥0) :
    MemLp (itoL2Process hB ℱ hBadp hind H t) 2 P :=
  (Lp.memLp (itoL2Value hB ℱ hBadp hind t H)).ae_eq
    (itoL2Process_ae_eq_value hB ℱ hBadp hind H t).symm

lemma itoL2Process_toLp (H : predictableL2Closure ℱ P) (t : ℝ≥0) :
    (itoL2Process_memLp_two hB ℱ hBadp hind H t).toLp
      (itoL2Process hB ℱ hBadp hind H t) = itoL2Value hB ℱ hBadp hind t H := by
  apply Lp.ext
  exact (itoL2Process_memLp_two hB ℱ hBadp hind H t).coeFn_toLp.trans
    (itoL2Process_ae_eq_value hB ℱ hBadp hind H t)

lemma itoL2Process_martingale (H : predictableL2Closure ℱ P) :
    Martingale (itoL2Process hB ℱ hBadp hind H) ℱ P :=
  martingale_condExp (itoTerminalIsometry hB ℱ hBadp hind H) ℱ P

lemma itoL2Process_condExp (H : predictableL2Closure ℱ P) (s t : ℝ≥0) (hst : s ≤ t) :
    P[itoL2Process hB ℱ hBadp hind H t | ℱ s] =ᵐ[P]
      itoL2Process hB ℱ hBadp hind H s :=
  (itoL2Process_martingale hB ℱ hBadp hind H).condExp_ae_eq hst

lemma itoL2Process_zero_time (H : predictableL2Closure ℱ P) :
    itoL2Process hB ℱ hBadp hind H 0 =ᵐ[P] 0 := by
  have h := itoL2Process_ae_eq_value hB ℱ hBadp hind H 0
  rw [itoL2Value_zero] at h
  exact h.trans (Lp.coeFn_zero ℝ 2 P)

lemma itoL2Process_integral_zero (H : predictableL2Closure ℱ P) (t : ℝ≥0) :
    (∫ ω, itoL2Process hB ℱ hBadp hind H t ω ∂P) = 0 := by
  have h := (itoL2Process_martingale hB ℱ hBadp hind H).setIntegral_eq
    (show (0 : ℝ≥0) ≤ t from bot_le) (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  exact h.symm.trans ((integral_congr_ae (itoL2Process_zero_time hB ℱ hBadp hind H)).trans
    (integral_zero Ω ℝ))

lemma itoL2Process_energy (H : predictableL2Closure ℱ P) (t : ℝ≥0) :
    (∫ ω, itoL2Process hB ℱ hBadp hind H t ω ^ 2 ∂P) =
      ∫ z in itoTimeWindow t, H.val z ^ 2 ∂volume.prod P := by
  calc
    _ = ∫ ω, (itoL2Value hB ℱ hBadp hind t H ω) ^ 2 ∂P :=
      integral_congr_ae (by
        filter_upwards [itoL2Process_ae_eq_value hB ℱ hBadp hind H t] with ω hω
        exact congrArg (fun a : ℝ => a ^ 2) hω)
    _ = ∫ z, (predictableL2Truncate ℱ P t H).val z ^ 2 ∂volume.prod P :=
      itoTerminalIsometry_energy hB ℱ hBadp hind (predictableL2Truncate ℱ P t H)
    _ = _ := by
      rw [← integral_indicator (itoTimeWindow_measurable t)]
      apply integral_congr_ae
      filter_upwards [predictableL2Truncate_coeFn ℱ P t H] with z hz
      rw [hz]
      by_cases hzt : z ∈ itoTimeWindow t
      · simp only [indicator_of_mem hzt]
      · simp only [indicator_of_notMem hzt, zero_pow (by decide : 2 ≠ 0)]

lemma itoL2Value_on_finite_coeFn (t : ℝ≥0) (x : PredictableInterval ℱ P →₀ ℝ) :
    (itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P x) : Ω → ℝ) =ᵐ[P]
      Finsupp.linearCombination ℝ
        (fun q => brownianIntervalIntegral B q.start q.stop q.coefficient t) x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact Lp.coeFn_zero ℝ 2 P
  | add x y hx hy =>
    simp only [map_add]
    exact (Lp.coeFn_add _ _).trans (hx.add hy)
  | single q c =>
    have hsingle : Finsupp.single q c = c • Finsupp.single q (1 : ℝ) := by simp
    rw [hsingle]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul]
    exact (Lp.coeFn_smul c _).trans ((itoL2Value_on_elementary_coeFn hB ℱ hBadp hind t q).const_smul c)

lemma itoL2Process_on_finite (H : PredictableInterval ℱ P →₀ ℝ) (t : ℝ≥0) :
    itoL2Process hB ℱ hBadp hind (intervalInputInClosure ℱ P H) t =ᵐ[P]
      Finsupp.linearCombination ℝ
        (fun q => brownianIntervalIntegral B q.start q.stop q.coefficient t) H :=
  (itoL2Process_ae_eq_value hB ℱ hBadp hind _ t).trans
    (itoL2Value_on_finite_coeFn hB ℱ hBadp hind t H)

lemma itoL2Process_on_simpleItoProcess
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (N : ℕ) (r : ℝ≥0) :
    let q : ℕ → PredictableInterval ℱ P := fun i =>
      ⟨t i, t (i + 1), ht i.le_succ, ξ i, hξ i, hξ2 i⟩
    itoL2Process hB ℱ hBadp hind
      (intervalInputInClosure ℱ P (∑ i ∈ Finset.range N, Finsupp.single (q i) 1)) r =ᵐ[P]
      simpleItoProcess B t ξ N r := by
  let q : ℕ → PredictableInterval ℱ P := fun i =>
    ⟨t i, t (i + 1), ht i.le_succ, ξ i, hξ i, hξ2 i⟩
  exact (itoL2Process_on_finite hB ℱ hBadp hind
    (∑ i ∈ Finset.range N, Finsupp.single (q i) 1) r).trans
    (Filter.Eventually.of_forall fun ω => by
      simp only [map_sum, Finsupp.linearCombination_single, one_smul, Finset.sum_apply]
      rfl)

end LaguerreGeneral.Internal
