import ISDE.Characteristic.EnhancedParticleResidual
import ISDE.Probability.GoodHittingLevels
import ISDE.Finite.ContinuousClosedExitMartingale
import ISDE.PathConvergence

/-! Capped exits for the sum of the absolute marked residuals and the
trace. The trace bound also controls the bracket on the stopped prefix. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- A common bound for the marked residuals and the particle coordinates. -/
noncomputable def residualTraceSize (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (t : Time) (p : Path OmegaPlus) : ℝ :=
  max (∑ i ∈ range K, |Y i t p|) (gamma (p t) : ℝ)

/-- The raw sensor used both for the finite martingale identities and for
the limit in the compact-open topology. -/
noncomputable def residualTraceSensor (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (R : ℝ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  R - residualTraceSize K Y t p

theorem stronglyAdapted_residualTraceSensor (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (hY : ∀ i, StronglyAdapted pathFiltration (Y i)) (R : ℝ) :
    StronglyAdapted pathFiltration (residualTraceSensor K Y R) := by
  intro t
  have he : StronglyAdapted pathFiltration (fun t (p : Path OmegaPlus) => p t) :=
    Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hg := (continuous_subtype_val.comp continuous_gamma).comp_stronglyMeasurable (he t)
  have hs : StronglyMeasurable[pathFiltration t] (fun p => ∑ i ∈ range K, |Y i t p|) :=
    (Finset.measurable_sum (range K) (fun i _ =>
      continuous_abs.measurable.comp (hY i t).measurable)).stronglyMeasurable
  exact stronglyMeasurable_const.sub
    (lipschitzWith_max.continuous.comp_stronglyMeasurable (hs.prodMk hg))

theorem continuous_residualTraceSize (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (p : Path OmegaPlus) (hY : ∀ i < K, Continuous (fun t => Y i t p)) :
    Continuous (fun t => residualTraceSize K Y t p) := by
  have hSum : Continuous (fun t => ∑ i ∈ range K, |Y i t p|) :=
    continuous_finsetSum _ fun i hi => (hY i (mem_range.mp hi)).abs
  exact hSum.max ((continuous_subtype_val.comp continuous_gamma).comp p.continuous)

theorem continuous_residualTraceSensor (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (p : Path OmegaPlus) (hY : ∀ i < K, Continuous (fun t => Y i t p)) (R : ℝ) :
    Continuous (fun t => residualTraceSensor K Y R t p) :=
  continuous_const.sub (continuous_residualTraceSize K Y p hY)

theorem exists_residualTraceSizeVersion {μ : Measure (Path OmegaPlus)} (K : ℕ)
    (Y : ℕ → Time → Path OmegaPlus → ℝ) (hYa : ∀ i, StronglyAdapted pathFiltration (Y i))
    (hYc : ∀ᵐ p ∂μ, ∀ i < K, Continuous (fun t => Y i t p)) :
    ∃ S : Path OmegaPlus → Path ℝ, Measurable S ∧
      ∀ᵐ p ∂μ, ∀ t, S p t = residualTraceSize K Y t p := by
  apply Finite.exists_continuousPath_version 0 (residualTraceSize K Y)
  · intro t
    have h := ((stronglyAdapted_residualTraceSensor K Y hYa 0 t).mono
      (pathFiltration.le t)).measurable.neg
    change Measurable (fun p => -(0 - residualTraceSize K Y t p)) at h
    simpa only [zero_sub, neg_neg] using h
  · exact hYc.mono fun p hp => continuous_residualTraceSize K Y p hp

theorem aemeasurable_stopped_residualTrace {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ) (hYa : ∀ i, StronglyAdapted pathFiltration (Y i))
    (hYc : ∀ᵐ p ∂μ, ∀ i < K, Continuous (fun t => Y i t p))
    (R : ℝ) (T : Time) (M : Time → Path OmegaPlus → ℝ) (hMa : StronglyAdapted pathFiltration M)
    (hMc : ∀ᵐ p ∂μ, Continuous (fun t => M t p)) (t : Time) :
    AEMeasurable (fun p => M (min t (boundedClosedExitTime (residualTraceSensor K Y R) T p)) p) μ := by
  let q := residualTraceSensor K Y R
  have hqC : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    hYc.mono fun p hp => continuous_residualTraceSensor K Y p hp R
  have hm : AEMeasurable (Finite.closedExitStopped q T M t) μ :=
    ((Finite.stronglyAdapted_closedExitStopped pathFiltration q
    (stronglyAdapted_residualTraceSensor K Y hYa R) T M hMa t).mono
      (pathFiltration.le t)).measurable.aemeasurable
  exact hm.congr ((Finite.ae_closedExitStopped_eq q T hqC M hMc).mono fun _ h => h t)

/-- Pass eventwise identities of the raw capped clock to the adapted
version, using a single almost-sure agreement for all times. -/
theorem martingale_closedExitStopped_of_raw {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (q : Time → Path OmegaPlus → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p)) (T : Time)
    (M : Time → Path OmegaPlus → ℝ) (hMa : StronglyAdapted pathFiltration M)
    (hMc : ∀ᵐ p ∂μ, Continuous (fun t => M t p))
    (hMi : ∀ t, Integrable (fun p => M (min t (boundedClosedExitTime q T p)) p) μ)
    (hEq : ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
      (∫ p in A, M (min t (boundedClosedExitTime q T p)) p ∂μ) =
        ∫ p in A, M (min s (boundedClosedExitTime q T p)) p ∂μ) :
    Martingale (Finite.closedExitStopped q T M) pathFiltration μ := by
  have he := Finite.ae_closedExitStopped_eq q T hqc M hMc
  apply Finite.martingale_of_setIntegral_eq pathFiltration _
    (Finite.stronglyAdapted_closedExitStopped pathFiltration q hqa T M hMa)
  · intro t
    exact (hMi t).congr (he.mono fun _ h => (h t).symm)
  · intro s t hst A hA
    rw [integral_congr_ae (ae_restrict_of_ae (he.mono fun _ h => h t)),
      integral_congr_ae (ae_restrict_of_ae (he.mono fun _ h => h s))]
    exact hEq s t hst A hA

theorem residualTraceSensor_nonneg_at_zero (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (p : Path OmegaPlus) (hY : ∀ i < K, Y i 0 p = 0) {R : ℝ}
    (hR : (gamma (p 0) : ℝ) ≤ R) : 0 ≤ residualTraceSensor K Y R 0 p := by
  have hs : (∑ i ∈ range K, |Y i 0 p|) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hY i (mem_range.mp hi), abs_zero]
  exact sub_nonneg.mpr (max_le (hs ▸ (gamma (p 0)).coe_nonneg.trans hR) hR)

theorem residualTraceSize_bounds (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    (p : Path OmegaPlus) (hY : ∀ i < K, Continuous (fun t => Y i t p))
    (hY₀ : ∀ i < K, Y i 0 p = 0) {R : ℝ}
    (hR : (gamma (p 0) : ℝ) ≤ R) (T : Time) (t : Time)
    (ht : t ≤ boundedClosedExitTime (residualTraceSensor K Y R) T p) :
    (∀ i < K, ‖Y i t p‖ ≤ R) ∧ (gamma (p t) : ℝ) ≤ R := by
  have hs := sub_nonneg.mp (boundedClosedExitTime_nonneg_through
    (residualTraceSensor K Y R) T p (continuous_residualTraceSensor K Y p hY R)
    (residualTraceSensor_nonneg_at_zero K Y p hY₀ hR) t ht)
  refine ⟨fun i hi => ?_, (le_max_right _ _).trans hs⟩
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (fun j _ => abs_nonneg (Y j t p)) (mem_range.mpr hi)).trans
    ((le_max_left _ _).trans hs)

/-- Every particle is nonnegative and bounded above by the enhanced trace. -/
theorem norm_particle_le_trace (a : OmegaPlus) (i : ℕ) :
    ‖(particles a).val i‖ ≤ (gamma a : ℝ) := by
  have hx := (particles a).property.2 i
  rw [Real.norm_of_nonneg hx]
  exact (le_mul_of_one_le_left hx (le_add_of_nonneg_left (Nat.cast_nonneg i))).trans
    (rank_mul_particle_le_gamma a i)

theorem tendstoUniformlyOn_residualTraceSize (K : ℕ)
    (Yn : ℕ → ℕ → Time → Path OmegaPlus → ℝ) (Y : ℕ → Time → Path OmegaPlus → ℝ)
    {pn : ℕ → Path OmegaPlus} {p : Path OmegaPlus} (hp : Tendsto pn atTop (𝓝 p))
    {U : Set Time} (hU : IsCompact U)
    (h : ∀ i < K, TendstoUniformlyOn (fun n t => Yn n i t (pn n))
      (fun t => Y i t p) atTop U) :
    TendstoUniformlyOn (fun n t => residualTraceSize K (Yn n) t (pn n))
      (fun t => residualTraceSize K Y t p) atTop U := by
  let Γ : C(OmegaPlus, ℝ) :=
    ⟨fun a => (gamma a : ℝ), continuous_subtype_val.comp continuous_gamma⟩
  have hg := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (((ContinuousMap.continuous_postcomp Γ).tendsto p).comp hp) U hU
  have hs (J : Finset ℕ) (hJ : J ⊆ range K) :
      TendstoUniformlyOn (fun n t => ∑ i ∈ J, |Yn n i t (pn n)|)
        (fun t => ∑ i ∈ J, |Y i t p|) atTop U := by
    induction J using Finset.induction_on with
    | empty =>
      simpa only [sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const U
    | insert i J hi ih =>
      have hiK := mem_range.mp (hJ (mem_insert_self i J))
      have ht : TendstoUniformlyOn (fun n t => |Yn n i t (pn n)|)
          (fun t => |Y i t p|) atTop U :=
        Real.uniformContinuous_abs.comp_tendstoUniformlyOn (h i hiK)
      have ha := ht.add (ih fun j hj => hJ (mem_insert_of_mem hj))
      change TendstoUniformlyOn (fun n t => |Yn n i t (pn n)| + ∑ j ∈ J, |Yn n j t (pn n)|)
        (fun t => |Y i t p| + ∑ j ∈ J, |Y j t p|) atTop U at ha
      simpa only [sum_insert hi] using ha
  have hPair := ((hs (range K) (fun _ hj => hj)).prodMk hg).seq_tendstoUniformlyOn
    (fun n => (n, n)) (tendsto_id.prodMk tendsto_id)
  exact lipschitzWith_max.uniformContinuous.comp_tendstoUniformlyOn hPair

theorem rawResidualClock_eq_cappedUpwardHitTime (K : ℕ)
    (Y : ℕ → Time → Path OmegaPlus → ℝ) (p : Path OmegaPlus) (S : Path ℝ)
    (hS : ∀ t, S t = residualTraceSize K Y t p) (T : Time) (R : ℝ) :
    boundedClosedExitTime (residualTraceSensor K Y R) T p = cappedUpwardHitTime T R S := by
  unfold boundedClosedExitTime cappedUpwardHitTime residualTraceSensor
  congr 1
  ext s
  change (s ≤ T ∧ R - residualTraceSize K Y s p ≤ 0) ∨ s = T ↔
    (s ≤ T ∧ R - S s ≤ 0) ∨ s = T
  rw [hS]

/-- Increasing caps and levels exhaust every continuous trace-residual path. -/
theorem tendsto_atTop_cappedUpwardHitTime (S : Path ℝ) {R : ℕ → ℝ} {T : ℕ → Time}
    (hR : Tendsto R atTop atTop) (hT : Tendsto T atTop atTop) :
    Tendsto (fun m => cappedUpwardHitTime (T m) (R m) S) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) L)).bddAbove_image
    S.continuous.continuousOn
  filter_upwards [(tendsto_atTop.mp hR (B + 1)), (tendsto_atTop.mp hT (L + 1))] with m hr ht
  have hLT : L < T m := lt_of_lt_of_le (lt_add_one L) ht
  by_contra! h
  obtain ⟨s, hs, hhit⟩ := (cappedUpwardHitTime_le_iff (T m) (R m) S hLT).mp h.le
  have hS := hB (mem_image_of_mem S ⟨bot_le,hs⟩)
  linarith

end ISDE
