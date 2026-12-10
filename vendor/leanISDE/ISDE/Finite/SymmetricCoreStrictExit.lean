import ISDE.Finite.ParticleStrictBarrier
import ISDE.Finite.SymmetricCoreMartingaleLimit

/-! A logarithmic exit estimate for arbitrary candidates of the closed
symmetric martingale problem, from a strictly positive simple start. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open ISDE.Approximation

variable {N : ℕ}

private theorem ae_start_of_symmetricMartingaleProblem {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ) :
    ∀ᵐ p ∂μ.toMeasure, p 0 = x := by
  have h := congrArg ProbabilityMeasure.toMeasure hMP.1
  rw [timeLaw, ProbabilityMeasure.toMeasure_map] at h
  apply (ae_map_iff (ContinuousMap.measurable_eval (0 : Time)).aemeasurable
    (measurableSet_singleton x)).mp
  rw [h]
  exact ae_eq_dirac id

private noncomputable def barrierSensor (R δ : ℝ) (t : Time) (p : Path (WFin N)) : ℝ :=
  min (strictBarrierProduct (p t).val - δ) (R - ‖(p t).val‖)

/-- First time the chamber barrier meets δ or the row norm meets R, capped at T. -/
noncomputable def strictBarrierThresholdExit (R δ : ℝ) (T : Time) (p : Path (WFin N)) : Time :=
  boundedClosedExitTime (barrierSensor R δ) T p

private def barrierCompact (R δ : ℝ) : Set (Fin N → ℝ) :=
  Metric.closedBall 0 R ∩ {z | Antitone z ∧ ∀ i, 0 ≤ z i} ∩
    {z | δ ≤ strictBarrierProduct z}

private theorem continuous_barrierSensor (R δ : ℝ) (p : Path (WFin N)) :
    Continuous (fun t => barrierSensor R δ t p) := by
  let h := continuous_subtype_val.comp p.continuous
  exact ((continuous_strictBarrierProduct.comp h).sub continuous_const).min
    (continuous_const.sub h.norm)

private theorem stronglyAdapted_barrierSensor (R δ : ℝ) :
    StronglyAdapted pathFiltration (barrierSensor (N := N) R δ) := by
  intro t
  have h := (Filtration.stronglyAdapted_natural
    (fun t => (ContinuousMap.measurable_eval (Y := WFin N) t).stronglyMeasurable)) t
  let f (x : WFin N) :=
    min (strictBarrierProduct x.val - δ) (R-‖x.val‖)
  have hf : Continuous f :=
    ((continuous_strictBarrierProduct.comp continuous_subtype_val).sub continuous_const).min
      (continuous_const.sub continuous_subtype_val.norm)
  exact hf.comp_stronglyMeasurable h

private theorem isCompact_barrierCompact (R δ : ℝ) : IsCompact (barrierCompact (N := N) R δ) :=
  (isCompact_closedBall _ _).inter_right isClosed_orderedNonnegative |>.inter_right
    (isClosed_Ici.preimage continuous_strictBarrierProduct)

private theorem barrierCompact_subset_strict {R δ : ℝ} (hδ : 0 < δ) :
    barrierCompact (N := N) R δ ⊆ strictPositiveFiniteChamber N := by
  intro z hz
  exact (strictBarrierProduct_pos_iff (⟨z,hz.1.2⟩ : WFin N)).mp (hδ.trans_le hz.2)

private theorem barrierSensor_nonneg_through_exit (R δ : ℝ) (T : Time) (p : Path (WFin N))
    (h0 : 0 ≤ barrierSensor R δ 0 p) (t : Time) (ht : t ≤ strictBarrierThresholdExit R δ T p) :
    0 ≤ barrierSensor R δ t p := by
  let τ := strictBarrierThresholdExit R δ T p
  by_cases hτ : τ = 0
  · have he : t = 0 := le_antisymm (hτ ▸ ht) bot_le
    simpa [he] using h0
  have hm : MapsTo (fun r => barrierSensor R δ r p) (Ico 0 τ) (Ici 0) :=
    fun r hr => (boundedClosedExitTime_before (barrierSensor R δ) T p r hr.2).le
  apply hm.closure_left (continuous_barrierSensor R δ p) isClosed_Ici
  rw [closure_Ico (Ne.symm hτ)]
  exact ⟨bot_le,ht⟩

private theorem mem_barrierCompact_through_exit (R δ : ℝ) (T : Time) (p : Path (WFin N))
    (h0 : 0 ≤ barrierSensor R δ 0 p) (t : Time) (ht : t ≤ strictBarrierThresholdExit R δ T p) :
    (p t).val ∈ barrierCompact R δ := by
  have h := barrierSensor_nonneg_through_exit R δ T p h0 t ht
  change 0 ≤ min _ _ at h
  obtain ⟨hδ,hR⟩ := le_min_iff.mp h
  exact ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using sub_nonneg.mp hR,
    (p t).property⟩, sub_nonneg.mp hδ⟩

/-- If a path stays within the radius and reaches the boundary before the
horizon, the barrier at the capped compact exit equals the tested threshold. -/
theorem strictBarrierProduct_eq_threshold_at_exit (R δ : ℝ) (T : Time) (p : Path (WFin N))
    (h0 : δ ≤ strictBarrierProduct (p 0).val) (hR : ∀ t ≤ T, ‖(p t).val‖ < R)
    (hHit : ∃ s ≤ T, strictBarrierProduct (p s).val = 0) (hδ : 0 < δ) :
    strictBarrierProduct (p (strictBarrierThresholdExit R δ T p)).val = δ := by
  let τ := strictBarrierThresholdExit R δ T p
  have hτT : τ ≤ T := boundedClosedExitTime_le (barrierSensor R δ) T p
  have hInit : 0 ≤ barrierSensor R δ 0 p :=
    le_min (sub_nonneg.mpr h0) (sub_nonneg.mpr (hR 0 bot_le).le)
  have hNonneg := barrierSensor_nonneg_through_exit R δ T p hInit τ le_rfl
  obtain ⟨s,hs,hs0⟩ := hHit
  have hHitSensor : barrierSensor R δ s p ≤ 0 := by
    apply (min_le_left _ _).trans
    simp [hs0,hδ.le]
  have hTouch : barrierSensor R δ τ p ≤ 0 := by
    rcases lt_or_eq_of_le hτT with hlt | he
    · exact boundedClosedExitTime_touch (barrierSensor R δ) T p (continuous_barrierSensor R δ p) hlt
    · have hτs : τ ≤ s := by
        by_contra hn
        exact (not_lt_of_ge hHitSensor)
          (boundedClosedExitTime_before (barrierSensor R δ) T p s (lt_of_not_ge hn))
      have hsτ : s = τ := le_antisymm (he ▸ hs) hτs
      simpa [hsτ] using hHitSensor
  have hfirst : 0 ≤ strictBarrierProduct (p τ).val - δ := (le_min_iff.mp hNonneg).1
  apply le_antisymm _ (sub_nonneg.mp hfirst)
  by_contra hn
  exact (not_lt_of_ge hTouch) (lt_min (sub_pos.mpr (lt_of_not_ge hn)) (sub_pos.mpr (hR τ hτT)))

/-- A uniform expectation bound for the logarithmic barrier at the first
threshold or radius exit, for every solution of the symmetric test problem. -/
theorem exists_strictBarrierExitExpectation_le {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    {R δ C : ℝ} (hR : ‖x.val‖ < R) (hδ : 0 < δ) (hδx : δ < strictBarrierProduct x.val)
    (hC : ∀ z : Fin N → ℝ, ‖z‖ ≤ R → 0 < strictBarrierProduct z →
      Real.log (strictBarrierProduct z) ≤ C) (T : Time) :
    ∃ Y : Path (WFin N) → ℝ, Integrable Y μ.toMeasure ∧
      (∀ᵐ p ∂μ.toMeasure,
        Y p = C - Real.log (strictBarrierProduct (p (strictBarrierThresholdExit R δ T p)).val) ∧ 0 ≤ Y p) ∧
      (∫ p, Y p ∂μ.toMeasure) ≤
        C - Real.log (strictBarrierProduct x.val) +
        max 0 (-vandermondeEigenvalue η N + (N:ℝ)*(η/2+1/2) + ((N:ℝ)*N)/2) * (T:ℝ) := by
  let P := μ.toMeasure
  let K := barrierCompact (N := N) R δ
  let τ := strictBarrierThresholdExit (N := N) R δ T
  let β : ℝ := max 0 (-vandermondeEigenvalue η N + (N:ℝ)*(η/2+1/2) + ((N:ℝ)*N)/2)
  let F (z : Fin N → ℝ) := C - Real.log (strictBarrierProduct z)
  have hK := isCompact_barrierCompact (N := N) R δ
  have hKU := barrierCompact_subset_strict (N := N) (R := R) hδ
  have hStart := ae_start_of_symmetricMartingaleProblem hMP
  have hStay : ∀ᵐ p ∂P, ∀ t ≤ τ p, (p t).val ∈ K := by
    filter_upwards [hStart] with p hp t ht
    apply mem_barrierCompact_through_exit R δ T p _ t ht
    change 0 ≤ min (strictBarrierProduct (p 0).val - δ) (R-‖(p 0).val‖)
    rw [hp]
    exact le_min (sub_nonneg.mpr hδx.le) (sub_nonneg.mpr hR.le)
  obtain ⟨g,hg,hgC,hgU,hgNear⟩ := exists_contDiff_strictParticleCutoff hK hKU F
    (fun z hz => contDiffAt_const.sub (contDiffAt_log_strictBarrierProduct z hz))
  obtain ⟨M,hM,hMspec⟩ := exists_stopped_formalMartingale_of_symmetricCore hMP g hg hgC
    (barrierSensor R δ) (stronglyAdapted_barrierSensor R δ)
    (Eventually.of_forall (continuous_barrierSensor R δ)) T hK
    (fun z hz => (hKU hz).1) hStay
  let Y (p : Path (WFin N)) := g (p (τ p)).val
  have hτm : AEMeasurable τ P :=
    aemeasurable_boundedClosedExitTime pathFiltration (barrierSensor R δ)
      (stronglyAdapted_barrierSensor R δ) (Eventually.of_forall (continuous_barrierSensor R δ)) T
  have hYm : AEMeasurable Y P :=
    (hg.continuous.measurable.comp measurable_subtype_coe).comp_aemeasurable
      (continuous_eval.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hτm))
  obtain ⟨D,hD⟩ := hgC.exists_bound_of_continuous hg.continuous
  have hYi : Integrable Y P := (integrable_const (μ := P) D).mono' hYm.aestronglyMeasurable
    (Eventually.of_forall fun p => hD _)
  have hτ (p : Path (WFin N)) : τ p ≤ T := boundedClosedExitTime_le (barrierSensor R δ) T p
  have hY : ∀ᵐ p ∂P, Y p = F (p (τ p)).val ∧ 0 ≤ Y p := by
    filter_upwards [hStay] with p hp
    have h := hp (τ p) le_rfl
    have he := (hgNear _ h).eq_of_nhds
    change Y p = F (p (τ p)).val at he
    refine ⟨he,?_⟩
    rw [he]
    apply sub_nonneg.mpr
    exact hC _ (by simpa [Metric.mem_closedBall, dist_zero_right] using h.1.1)
      (hδ.trans_le h.2)
  have hM0 : M 0 =ᵐ[P] 0 := hMspec.mono fun p hp => by simpa using hp 0
  have hMmean : (∫ p, M T p ∂P) = 0 := by
    have h := hM.setIntegral_eq (zero_le : (0:Time) ≤ T)
      (s := univ) MeasurableSet.univ
    rw [Measure.restrict_univ, integral_congr_ae hM0] at h
    simpa only [Pi.zero_apply, integral_zero] using h.symm
  have hMeanBound : ∀ᵐ p ∂P, Y p ≤ F x.val + M T p + β*(T:ℝ) := by
    filter_upwards [hStay,hStart,hMspec] with p hp h0 hm
    let H (r : ℝ) := unscaledInteractingGenerator η g (p r.toNNReal).val
    have hc : Continuous H :=
      (continuous_unscaledInteractingGenerator_of_tsupport_subset η (hg.of_le (by simp)) hgU).comp
        (continuous_subtype_val.comp (p.continuous.comp continuous_real_toNNReal))
    have hLp : ∀ r ∈ Icc (0:ℝ) (τ p:ℝ), H r ≤ β := by
      intro r hr
      have hv : (p r.toNNReal).val ∈ K :=
        hp _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      have hz := hKU hv
      change unscaledInteractingGenerator η g (p r.toNNReal).val ≤ β
      rw [unscaledInteractingGenerator_congr_of_eventuallyEq η (hgNear _ hv),
        unscaledInteractingGenerator_const_sub]
      have hβ := le_max_right 0
        (-vandermondeEigenvalue η N + (N:ℝ)*(η/2+1/2) + ((N:ℝ)*N)/2)
      exact (neg_le_neg (strictBarrierGenerator_lower η _ hz)).trans (by dsimp [β]; linarith)
    have hI : (∫ r in (0:ℝ)..(τ p:ℝ), H r) ≤ β*(T:ℝ) := by
      calc
        _ ≤ ∫ _r in (0:ℝ)..(τ p:ℝ), β :=
          intervalIntegral.integral_mono_on (τ p).coe_nonneg
            (hc.intervalIntegrable _ _) intervalIntegrable_const hLp
        _ = β*(τ p:ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hτ p) (le_max_left _ _)
    have hMe := hm T
    change M T p = g (p (min T (τ p))).val - g (p 0).val -
      ∫ r in (0:ℝ)..((min T (τ p):Time):ℝ), H r at hMe
    rw [min_eq_right (hτ p)] at hMe
    change M T p = Y p - g (p 0).val - ∫ r in (0:ℝ)..(τ p:ℝ), H r at hMe
    have he := (hgNear _ (hp 0 bot_le)).eq_of_nhds
    rw [he,h0] at hMe
    linarith
  refine ⟨Y,hYi,hY,?_⟩
  have hI₁ : Integrable (fun _ : Path (WFin N) => F x.val) P := integrable_const _
  have hI₂ : Integrable (fun p : Path (WFin N) => F x.val + M T p) P := hI₁.add (hM.integrable T)
  have hI₃ : Integrable (fun _ : Path (WFin N) => β*(T:ℝ)) P := integrable_const _
  have h := integral_mono_ae hYi (hI₂.add hI₃) hMeanBound
  simp only [Pi.add_apply] at h
  rw [integral_add hI₂ hI₃, integral_add hI₁ (hM.integrable T),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, hMmean, add_zero] at h
  exact h

end ISDE.Finite
