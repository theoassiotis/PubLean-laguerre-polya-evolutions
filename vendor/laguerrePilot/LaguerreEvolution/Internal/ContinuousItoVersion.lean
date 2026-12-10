module

public import LaguerreEvolution.Internal.CountableMartingaleMaximal
public import LaguerreEvolution.Internal.FastItoApproximation
public import LaguerreEvolution.Internal.ContinuousProcessLimits
public import LaguerreEvolution.Internal.ContinuousAdaptedDensity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! A produced common continuous martingale version of the completed Itô
integral, and uniqueness up to indistinguishability. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma measure_le_of_radius_mul_le (ε : ℝ≥0) (hε : 0 < ε) (A : Set Ω)
    (h : (ε : ℝ≥0∞) * P A ≤ (ε : ℝ≥0∞) ^ 2) : P A ≤ (ε : ℝ≥0∞) := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top P A) ENNReal.coe_ne_top).mp
  have hr := ENNReal.toReal_mono (by finiteness : (ε : ℝ≥0∞) ^ 2 ≠ ∞) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hr
  change (P A).toReal ≤ (ε : ℝ)
  by_contra! hgt
  have hp := mul_pos (show 0 < (ε : ℝ) from hε) (sub_pos.mpr hgt)
  nlinarith only [hr, hp]

variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

include hB hBadp hind in
lemma finiteIto_ae_eventually_uniform_increments (x : ℕ → PredictableInterval ℱ P →₀ ℝ)
    (hx : ∀ n, ‖intervalInputInClosure ℱ P (x (n + 1) - x n)‖ ≤ (itoApproxRadius n : ℝ) ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t,
      ‖finiteIntervalItoProcess B ℱ P (x (n + 1) - x n) t ω‖ ≤ (itoApproxRadius n : ℝ) := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq ℝ≥0
  let A : ℕ → Set Ω := fun n => {ω | ∃ k,
    (itoApproxRadius n : ℝ) ≤ ‖finiteIntervalItoProcess B ℱ P (x (n + 1) - x n) (u k) ω‖}
  have hA (n) : P (A n) ≤ (itoApproxRadius n : ℝ≥0∞) := by
    have hmax := countable_martingale_maximal ℱ
      (finiteIntervalItoProcess B ℱ P (x (n + 1) - x n))
      (finiteIntervalItoProcess_martingale hB.toIsPreBrownianReal ℱ hBadp hind _)
      ‖intervalInputInClosure ℱ P (x (n + 1) - x n)‖
      (finiteIntervalItoProcess_integral_norm_le hB.toIsPreBrownianReal ℱ hBadp hind _) u
      (itoApproxRadius n)
    apply measure_le_of_radius_mul_le (itoApproxRadius n) (itoApproxRadius_pos n) (A n)
    apply hmax.trans
    calc
      _ ≤ ENNReal.ofReal ((itoApproxRadius n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (hx n)
      _ = _ := by rw [ENNReal.ofReal_pow (itoApproxRadius n).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hsum : (∑' n, P (A n)) ≠ ∞ := by
    exact ne_of_lt ((ENNReal.tsum_le_tsum hA).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr itoApproxRadius_summable)))
  filter_upwards [ae_eventually_notMem hsum,
    ae_all_iff.mpr (fun n => finiteIntervalItoProcess_continuous_paths ℱ hB (x (n + 1) - x n))]
      with ω hω hcont
  filter_upwards [hω] with n hn
  intro t
  refine hu.induction_on t (isClosed_le (hcont n).norm continuous_const) ?_
  intro k
  exact (lt_of_not_ge (fun h => hn ⟨k, h⟩)).le

lemma exists_continuous_ito_version (H : predictableL2Closure ℱ P) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
          (∀ t, MemLp (M t) 2 P) ∧
            ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H := by
  obtain ⟨x, hxconv, hxinc⟩ := exists_fast_ito_approximation ℱ P H
  let F : ℕ → ℝ≥0 → Ω → ℝ := fun n => finiteIntervalItoProcess B ℱ P (x n)
  let M : ℝ≥0 → Ω → ℝ := fun t ω => limsup (fun n => F n t ω) atTop
  have hF (n) : Martingale (F n) ℱ P :=
    finiteIntervalItoProcess_martingale hB.toIsPreBrownianReal ℱ hBadp hind (x n)
  have hMadp : StronglyAdapted ℱ M := by
    intro t
    exact (Measurable.limsup (fun n => (hF n).stronglyMeasurable t |>.measurable)).stronglyMeasurable
  have hlimit : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) ∧
      ∀ t, Tendsto (fun n => F n t ω) atTop (nhds (M t ω)) := by
    filter_upwards [finiteIto_ae_eventually_uniform_increments hB ℱ hBadp hind x hxinc,
      ae_all_iff.mpr (fun n => finiteIntervalItoProcess_continuous_paths ℱ hB (x n))]
        with ω hinc hcont
    apply continuous_limsup_of_summable_increments (fun n t => F n t ω) hcont
      (fun n => (itoApproxRadius n : ℝ)) itoApproxRadius_summable
    filter_upwards [hinc] with n hn t
    simpa only [F, map_sub, Pi.sub_apply] using hn t
  have heq (t) : M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H := by
    have hLp := itoL2Value_tendsto hB.toIsPreBrownianReal ℱ hBadp hind t atTop
      (fun n => intervalInputInClosure ℱ P (x n)) H hxconv
    have hpoint : ∀ᵐ ω ∂P, Tendsto
        (fun n => itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t (intervalInputInClosure ℱ P (x n)) ω)
        atTop (nhds (M t ω)) := by
      filter_upwards [hlimit, ae_all_iff.mpr (fun n =>
        finiteIntervalItoProcess_ae_eq_value hB.toIsPreBrownianReal ℱ hBadp hind (x n) t)] with ω hlim hω
      exact (hlim.2 t).congr' (Filter.Eventually.of_forall fun n => hω n)
    exact tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae (fun n => (Lp.memLp _).aestronglyMeasurable) hpoint)
      (tendstoInMeasure_of_tendsto_Lp hLp)
  refine ⟨M, hMadp, ?_, hlimit.mono fun _ h => h.1, ?_, heq⟩
  · apply (itoL2Process_martingale hB.toIsPreBrownianReal ℱ hBadp hind H).congr hMadp
    intro t
    exact (itoL2Process_ae_eq_value hB.toIsPreBrownianReal ℱ hBadp hind H t).trans (heq t).symm
  · intro t
    exact (Lp.memLp _).ae_eq (heq t).symm

lemma continuous_ito_versions_indistinguishable (H : predictableL2Closure ℱ P)
    (M N : ℝ≥0 → Ω → ℝ)
    (hM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hMI : ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H)
    (hNI : ∀ t, N t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H) :
    M ≡ᵐ[P] N :=
  continuous_process_indistinguishable M N hM hN (fun t => (hMI t).trans (hNI t).symm)

end LaguerreGeneral.Internal
