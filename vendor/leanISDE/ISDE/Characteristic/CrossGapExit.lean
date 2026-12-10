import ISDE.Characteristic.CrossGapGenerator
import ISDE.Finite.MatrixCanonicalSpectralPersistence
import ISDE.Finite.ParticlePositivePathLaw
import ISDE.Finite.PhysicalSymmetricMartingaleProblem
import ISDE.Finite.SymmetricCoreStrictExit
import ISDE.Theorem1_3Reduction
import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! Finite stopped barrier estimates for (119) and the induction in §4.1
of arXiv:2408.00717v2. The paths have unscaled coordinates and the lower
threshold is specified in the paper's scaled coordinates. -/

open Filter Function Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The barrier reach sensor and lower-coordinate sensor, jointly. -/
noncomputable def crossGapExitSensor (cut i : Fin N) (R ε : ℝ)
    (t : Time) (p : Path (WFin N)) : ℝ :=
  min (R - crossGapBarrierAmbient cut (p t).val) ((p t).val i - (N : ℝ) * ε)

/-- Capped first reach of the barrier level or the lower head threshold. -/
noncomputable def crossGapExitTime (cut i : Fin N) (R ε : ℝ) (T : Time)
    (p : Path (WFin N)) : Time :=
  boundedClosedExitTime (crossGapExitSensor cut i R ε) T p

private theorem measurable_crossGapBarrierAmbient (cut : Fin N) :
    Measurable (crossGapBarrierAmbient cut) := by
  unfold crossGapBarrierAmbient
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  exact (Real.measurable_log.comp (measurable_pi_apply a)).sub
    (Real.measurable_log.comp ((measurable_pi_apply a).sub (measurable_pi_apply b)))

private theorem stronglyMeasurable_pathEval (t : Time) :
    StronglyMeasurable[pathFiltration t] (fun p : Path (WFin N) => p t) :=
  Filtration.stronglyAdapted_natural
    (fun t => (ContinuousMap.measurable_eval (Y := WFin N) t).stronglyMeasurable) t

theorem stronglyAdapted_crossGapExitSensor (cut i : Fin N) (R ε : ℝ) :
    StronglyAdapted pathFiltration (crossGapExitSensor cut i R ε) := by
  intro t
  let f (z : WFin N) := min (R - crossGapBarrierAmbient cut z.val) (z.val i - (N : ℝ) * ε)
  have hf : Measurable f := (measurable_const.sub
    ((measurable_crossGapBarrierAmbient cut).comp measurable_subtype_coe)).min
    (((measurable_pi_apply i).comp measurable_subtype_coe).sub measurable_const)
  exact (hf.comp (stronglyMeasurable_pathEval t).measurable).stronglyMeasurable

/-- On each simple positive path, the totalized logarithmic sensor is continuous. -/
theorem continuous_crossGapExitSensor (cut i : Fin N) (R ε : ℝ) (p : Path (WFin N))
    (hp : ∀ t, (p t).val ∈ strictPositiveFiniteChamber N) :
    Continuous (fun t => crossGapExitSensor cut i R ε t p) := by
  have hX : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
  have hF : Continuous (fun t => crossGapBarrierAmbient cut (p t).val) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp' (f := fun s : Time => (p s).val)
        (contDiffAt_crossGapBarrierAmbient cut (hp t)).continuousAt hX.continuousAt
  exact (continuous_const.sub hF).min (((continuous_apply i).comp hX).sub continuous_const)

private noncomputable def compactCrossGapSensor (cut i : Fin N) (R ε : ℝ) (n : ℕ)
    (t : Time) (p : Path (WFin N)) : ℝ :=
  min (crossGapExitSensor cut i R ε t p) (strictInteriorSensor N n (p t).val)

private theorem stronglyAdapted_compactCrossGapSensor (cut i : Fin N) (R ε : ℝ) (n : ℕ) :
    StronglyAdapted pathFiltration (compactCrossGapSensor cut i R ε n) := by
  intro t
  exact ((stronglyAdapted_crossGapExitSensor cut i R ε t).measurable.min
    (((continuous_strictInteriorSensor N n).comp continuous_subtype_val).measurable.comp
      (stronglyMeasurable_pathEval t).measurable)).stronglyMeasurable

private theorem continuous_compactCrossGapSensor (cut i : Fin N) (R ε : ℝ) (n : ℕ)
    (p : Path (WFin N)) (hp : ∀ t, (p t).val ∈ strictPositiveFiniteChamber N) :
    Continuous (fun t => compactCrossGapSensor cut i R ε n t p) :=
  (continuous_crossGapExitSensor cut i R ε p hp).min
    ((continuous_strictInteriorSensor N n).comp (continuous_subtype_val.comp p.continuous))

private theorem mem_strictCompact_through_compactCrossGapExit (cut i : Fin N) (R ε : ℝ)
    (T : Time) (n : ℕ) (p : Path (WFin N)) (h0 : (p 0).val ∈ strictInterior N n)
    (t : Time) (ht : t ≤ boundedClosedExitTime (compactCrossGapSensor cut i R ε n) T p) :
    (p t).val ∈ strictCompact N n := by
  let τ := boundedClosedExitTime (compactCrossGapSensor cut i R ε n) T p
  have hBefore (s : Time) (hs : s < τ) : (p s).val ∈ strictCompact N n := by
    have h := boundedClosedExitTime_before (compactCrossGapSensor cut i R ε n) T p s hs
    exact strictInterior_subset N n ((strictInteriorSensor_pos_iff N n _).mp
      (lt_min_iff.mp h).2)
  rcases lt_or_eq_of_le ht with hs | he
  · exact hBefore t hs
  rw [he]
  change (p τ).val ∈ strictCompact N n
  rcases eq_zero_or_pos τ with hτ | hτ
  · rw [hτ]
    exact strictInterior_subset N n h0
  · have hclosure : closure (Iio τ) ⊆ (fun t => (p t).val) ⁻¹' strictCompact N n :=
      closure_minimal hBefore ((isCompact_strictCompact N n).isClosed.preimage
        (continuous_subtype_val.comp p.continuous))
    apply hclosure
    rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0,hτ⟩)]
    exact mem_Iic.mpr le_rfl

private theorem eventually_compactCrossGapExit_eq (cut i : Fin N) (R ε : ℝ) (T : Time)
    (p : Path (WFin N)) (hp : ∀ t, (p t).val ∈ strictPositiveFiniteChamber N) :
    ∀ᶠ n : ℕ in atTop,
      boundedClosedExitTime (compactCrossGapSensor cut i R ε n) T p = crossGapExitTime cut i R ε T p := by
  let X (t : Time) := (p t).val
  have hX : Continuous X := continuous_subtype_val.comp p.continuous
  have hK : IsCompact (X '' Icc (0 : Time) T) := isCompact_Icc.image hX
  have hKU : X '' Icc (0 : Time) T ⊆ strictPositiveFiniteChamber N := by
    rintro _ ⟨u,_,rfl⟩
    exact hp u
  filter_upwards [eventually_subset_strictInterior hK hKU] with n hn
  have hE : {s | s ≤ T ∧ compactCrossGapSensor cut i R ε n s p ≤ 0} =
      {s | s ≤ T ∧ crossGapExitSensor cut i R ε s p ≤ 0} := by
    ext s
    change (s ≤ T ∧ min (crossGapExitSensor cut i R ε s p) (strictInteriorSensor N n (X s)) ≤ 0) ↔ _
    simp only [Set.mem_ofPred_eq]
    apply and_congr_right
    intro hs
    have hpos := (strictInteriorSensor_pos_iff N n _).mpr
      (hn ⟨s,⟨bot_le,hs⟩,rfl⟩)
    simp only [min_le_iff, not_le_of_gt hpos, or_false]
  unfold crossGapExitTime boundedClosedExitTime
  rw [hE]

private theorem crossGapGenerator_le_of_head (η : ℝ) (cut i : Fin N) {z : Fin N → ℝ}
    (hz : z ∈ strictPositiveFiniteChamber N) (hLast : ∀ j < cut, j ≤ i)
    {ε : ℝ} (hε : 0 < ε) (hHead : (N : ℝ) * ε ≤ z i) :
    unscaledInteractingGenerator η (crossGapBarrierAmbient cut) z ≤ (cut.val : ℝ) / (2 * ε) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt cut.isLt)
  have hconst (j : Fin N) (hj : j ∈ Finset.Iio cut) :
      ((N - cut.val : ℕ) : ℝ) / (2 * z j) ≤ 1 / (2 * ε) := by
    have hnum : ((N - cut.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N cut.val
    have hden : (N : ℝ) * ε ≤ z j := hHead.trans (hz.1.antitone (hLast j (mem_Iio.mp hj)))
    calc
      _ ≤ (N : ℝ) / (2 * z j) := div_le_div_of_nonneg_right hnum (by positivity [hz.2 j])
      _ ≤ (N : ℝ) / (2 * ((N : ℝ) * ε)) := div_le_div_of_nonneg_left hN.le (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
      _ = _ := by field_simp
  calc
    _ ≤ ∑ j ∈ Finset.Iio cut, ((N - cut.val : ℕ) : ℝ) / (2 * z j) :=
      unscaledInteractingGenerator_crossGapBarrierAmbient_le η cut hz
    _ ≤ ∑ _j ∈ Finset.Iio cut, 1 / (2 * ε) := sum_le_sum hconst
    _ = _ := by rw [sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one_div]

private theorem aemeasurable_crossGapBarrierAmbient_at_exit
    {μ : ProbabilityMeasure (Path (WFin N))} (cut : Fin N)
    (q : Time → Path (WFin N) → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂μ.toMeasure, Continuous (fun t => q t p)) (T : Time) :
    AEMeasurable (fun p => crossGapBarrierAmbient cut (p (boundedClosedExitTime q T p)).val)
      μ.toMeasure := by
  have hτ := aemeasurable_boundedClosedExitTime pathFiltration q hqa hqc T
  exact ((measurable_crossGapBarrierAmbient cut).comp measurable_subtype_coe).comp_aemeasurable
    (continuous_eval.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hτ))

private theorem ae_start_of_crossGapMartingaleProblem {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ) :
    ∀ᵐ p ∂μ.toMeasure, p 0 = x := by
  have h := congrArg ProbabilityMeasure.toMeasure hMP.1
  rw [timeLaw, ProbabilityMeasure.toMeasure_map] at h
  apply (ae_map_iff (ContinuousMap.measurable_eval (0 : Time)).aemeasurable
    (measurableSet_singleton x)).mp
  rw [h]
  exact ae_eq_dirac id

private theorem compactCrossGap_expectation_le {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, (p t).val ∈ strictPositiveFiniteChamber N)
    (cut i : Fin N) (hLast : ∀ j < cut, j ≤ i) {R ε : ℝ} (hε : 0 < ε)
    (hHead : (N : ℝ) * ε ≤ x.val i) (hR : crossGapBarrier cut x ≤ R)
    (T : Time) (n : ℕ) (hxn : x.val ∈ strictInterior N n) :
    let Y (p : Path (WFin N)) := crossGapBarrierAmbient cut
      (p (boundedClosedExitTime (compactCrossGapSensor cut i R ε n) T p)).val
    Integrable Y μ.toMeasure ∧ (∀ᵐ p ∂μ.toMeasure, ‖Y p‖ ≤ R) ∧
      (∫ p, Y p ∂μ.toMeasure) ≤ crossGapBarrier cut x + (cut.val : ℝ) / (2 * ε) * (T : ℝ) := by
  let P := μ.toMeasure
  let q := compactCrossGapSensor cut i R ε n
  let τ := boundedClosedExitTime q T
  let F := crossGapBarrierAmbient cut
  let Y (p : Path (WFin N)) := F (p (τ p)).val
  let β : ℝ := (cut.val : ℝ) / (2 * ε)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hx := strictCompact_subset N n (strictInterior_subset N n hxn)
  have hxF : F x.val = crossGapBarrier cut x := crossGapBarrierAmbient_eq_crossGapBarrier cut x hx.1
  have hStart := ae_start_of_crossGapMartingaleProblem hMP
  have hqa := stronglyAdapted_compactCrossGapSensor cut i R ε n
  have hqc : ∀ᵐ p ∂P, Continuous (fun t => q t p) :=
    hStrict.mono fun p hp => continuous_compactCrossGapSensor cut i R ε n p hp
  have hτ (p : Path (WFin N)) : τ p ≤ T := boundedClosedExitTime_le q T p
  have hStay : ∀ᵐ p ∂P, ∀ t ≤ τ p, (p t).val ∈ strictCompact N n := by
    filter_upwards [hStart] with p hp t ht
    exact mem_strictCompact_through_compactCrossGapExit cut i R ε T n p (hp.symm ▸ hxn) t ht
  have hPos : ∀ᵐ p ∂P, ∀ t ≤ τ p, 0 ≤ crossGapExitSensor cut i R ε t p := by
    filter_upwards [hStart,hqc] with p h0 hc t ht
    have hinit : 0 ≤ q 0 p := by
      change 0 ≤ min (min (R - F (p 0).val) ((p 0).val i - (N : ℝ)*ε))
        (strictInteriorSensor N n (p 0).val)
      rw [h0,hxF]
      exact le_min (le_min (sub_nonneg.mpr hR) (sub_nonneg.mpr hHead))
        ((strictInteriorSensor_pos_iff N n _).mpr hxn).le
    exact (le_min_iff.mp (boundedClosedExitTime_nonneg_through q T p hc hinit t ht)).1
  have hYBound : ∀ᵐ p ∂P, ‖Y p‖ ≤ R := by
    filter_upwards [hPos,hStrict] with p hp hs
    have hF : 0 ≤ Y p := by
      change 0 ≤ crossGapBarrierAmbient cut (p (τ p)).val
      rw [crossGapBarrierAmbient_eq_crossGapBarrier cut _ (hs (τ p)).1]
      exact crossGapBarrier_nonneg cut _ (hs (τ p)).1
    rw [Real.norm_of_nonneg hF]
    exact sub_nonneg.mp (le_min_iff.mp (hp (τ p) le_rfl)).1
  have hYi : Integrable Y P := (integrable_const R).mono'
    (aemeasurable_crossGapBarrierAmbient_at_exit cut q hqa hqc T).aestronglyMeasurable hYBound
  let K := strictCompact N n
  have hK := isCompact_strictCompact N n
  have hKU := strictCompact_subset N n
  obtain ⟨g,hg,hgC,hgU,hgNear⟩ := exists_contDiff_strictParticleCutoff hK hKU F
    (fun _ hz => contDiffAt_crossGapBarrierAmbient cut hz)
  obtain ⟨M,hM,hMspec⟩ := exists_stopped_formalMartingale_of_symmetricCore hMP g hg hgC
    q hqa hqc T hK (fun z hz => (hKU hz).1) hStay
  have hM0 : M 0 =ᵐ[P] 0 := hMspec.mono fun p hp => by simpa using hp 0
  have hMmean : (∫ p, M T p ∂P) = 0 := by
    have h := hM.setIntegral_eq (zero_le : (0 : Time) ≤ T) (s := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ,integral_congr_ae hM0] at h
    simpa only [Pi.zero_apply,integral_zero] using h.symm
  have hMeanBound : ∀ᵐ p ∂P, Y p ≤ crossGapBarrier cut x + M T p + β * (T : ℝ) := by
    filter_upwards [hStay,hStart,hPos,hMspec] with p hp h0 hQ hm
    let H (r : ℝ) := unscaledInteractingGenerator η g (p r.toNNReal).val
    have hc : Continuous H :=
      (continuous_unscaledInteractingGenerator_of_tsupport_subset η (hg.of_le (by simp)) hgU).comp
        (continuous_subtype_val.comp (p.continuous.comp continuous_real_toNNReal))
    have hLp : ∀ r ∈ Icc (0 : ℝ) (τ p : ℝ), H r ≤ β := by
      intro r hr
      have htime := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hv := hp r.toNNReal htime
      have hhead := sub_nonneg.mp (le_min_iff.mp (hQ r.toNNReal htime)).2
      change unscaledInteractingGenerator η g (p r.toNNReal).val ≤ β
      rw [unscaledInteractingGenerator_congr_of_eventuallyEq η (hgNear _ hv)]
      exact crossGapGenerator_le_of_head η cut i (hKU hv) hLast hε hhead
    have hI : (∫ r in (0 : ℝ)..(τ p : ℝ), H r) ≤ β * (T : ℝ) := by
      calc
        _ ≤ ∫ _r in (0 : ℝ)..(τ p : ℝ), β :=
          intervalIntegral.integral_mono_on (τ p).coe_nonneg
            (hc.intervalIntegrable _ _) intervalIntegrable_const hLp
        _ = β * (τ p : ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hτ p) hβ
    have hMe := hm T
    change M T p = g (p (min T (τ p))).val - g (p 0).val -
      ∫ r in (0 : ℝ)..((min T (τ p) : Time) : ℝ), H r at hMe
    rw [min_eq_right (hτ p), (hgNear _ (hp (τ p) le_rfl)).eq_of_nhds,
      (hgNear _ (hp 0 bot_le)).eq_of_nhds, h0, hxF] at hMe
    change M T p = Y p - crossGapBarrier cut x - ∫ r in (0 : ℝ)..(τ p : ℝ), H r at hMe
    linarith
  refine ⟨hYi,hYBound,?_⟩
  have hI₁ : Integrable (fun _ : Path (WFin N) => crossGapBarrier cut x) P := integrable_const _
  have hI₂ : Integrable (fun p : Path (WFin N) => crossGapBarrier cut x + M T p) P :=
    hI₁.add (hM.integrable T)
  have hI₃ : Integrable (fun _ : Path (WFin N) => β * (T : ℝ)) P := integrable_const _
  have h := integral_mono_ae hYi (hI₂.add hI₃) hMeanBound
  simp only [Pi.add_apply] at h
  rw [integral_add hI₂ hI₃,integral_add hI₁ (hM.integrable T),integral_const,integral_const,
    probReal_univ,one_smul,one_smul,hMmean,add_zero] at h
  exact h

/-- The stopped expectation of the finite cross-cut barrier, with the
lower threshold ε in the scaled coordinates from (10). -/
theorem crossGapExit_expectation_le {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    (hx : x.val ∈ strictPositiveFiniteChamber N)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, (p t).val ∈ strictPositiveFiniteChamber N)
    (cut i : Fin N) (hLast : ∀ j < cut, j ≤ i) {R ε : ℝ} (hε : 0 < ε)
    (hHead : (N : ℝ) * ε ≤ x.val i) (hR : crossGapBarrier cut x ≤ R) (T : Time) :
    let Y (p : Path (WFin N)) := crossGapBarrier cut (p (crossGapExitTime cut i R ε T p))
    Integrable Y μ.toMeasure ∧
      (∫ p, Y p ∂μ.toMeasure) ≤ crossGapBarrier cut x + (cut.val : ℝ) / (2 * ε) * (T : ℝ) := by
  let P := μ.toMeasure
  let Y (p : Path (WFin N)) := crossGapBarrierAmbient cut (p (crossGapExitTime cut i R ε T p)).val
  have hxi : ∀ᶠ n in atTop, x.val ∈ strictInterior N n :=
    (eventually_subset_strictInterior (isCompact_singleton (x := x.val))
      (singleton_subset_iff.mpr hx)).mono (fun _ h => h (mem_singleton _))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hxi
  let Yc (n : ℕ) (p : Path (WFin N)) := crossGapBarrierAmbient cut
    (p (boundedClosedExitTime (compactCrossGapSensor cut i R ε (n + n₀)) T p)).val
  have hE (n : ℕ) := compactCrossGap_expectation_le hMP hStrict cut i hLast hε hHead hR T
    (n + n₀) (hn₀ _ (Nat.le_add_left n₀ n))
  have hC : ∀ᵐ p ∂P, ∀ᶠ n in atTop, Yc n p = Y p := by
    filter_upwards [hStrict] with p hp
    obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_compactCrossGapExit_eq cut i R ε T p hp)
    refine eventually_atTop.mpr ⟨m, fun n hn => ?_⟩
    simp only [Yc,Y,hm _ (hn.trans (Nat.le_add_right n n₀))]
  have hBound : ∀ᵐ p ∂P, ‖Y p‖ ≤ R := by
    filter_upwards [ae_all_iff.mpr (fun n => (hE n).2.1),hC] with p hp hEq
    obtain ⟨n,hn⟩ := hEq.exists
    exact hn ▸ hp n
  have hYm : AEMeasurable Y P := aemeasurable_crossGapBarrierAmbient_at_exit cut _
    (stronglyAdapted_crossGapExitSensor cut i R ε)
    (hStrict.mono fun p hp => continuous_crossGapExitSensor cut i R ε p hp) T
  have hYi : Integrable Y P := (integrable_const R).mono' hYm.aestronglyMeasurable hBound
  have hLim : Tendsto (fun n => ∫ p, Yc n p ∂P) atTop (𝓝 (∫ p, Y p ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => (hE n).1.aestronglyMeasurable) (integrable_const R) (fun n => (hE n).2.1)
      (hC.mono fun p hp => tendsto_const_nhds.congr' (hp.mono fun _ hn => hn.symm))
  have hMean := le_of_tendsto hLim (Eventually.of_forall fun n => (hE n).2.2)
  have he : Y =ᵐ[P] (fun p => crossGapBarrier cut (p (crossGapExitTime cut i R ε T p))) := by
    filter_upwards [hStrict] with p hp
    exact crossGapBarrierAmbient_eq_crossGapBarrier cut _ (hp _).1
  refine ⟨hYi.congr he,?_⟩
  rw [← integral_congr_ae he]
  exact hMean

private theorem crossGapBarrier_ge_at_exit_of_hit (cut i : Fin N) (R ε : ℝ) (T : Time)
    (p : Path (WFin N)) (hp : ∀ t, (p t).val ∈ strictPositiveFiniteChamber N)
    {s : Time} (hs : s ≤ T) (hhit : R ≤ crossGapBarrier cut (p s))
    (hHead : ∀ r ≤ s, (N : ℝ) * ε < (p r).val i) :
    R ≤ crossGapBarrier cut (p (crossGapExitTime cut i R ε T p)) := by
  let q := crossGapExitSensor cut i R ε
  let τ := boundedClosedExitTime q T p
  have hqc := continuous_crossGapExitSensor cut i R ε p hp
  have hsQ : q s p ≤ 0 := by
    apply (min_le_left _ _).trans
    rw [crossGapBarrierAmbient_eq_crossGapBarrier cut _ (hp s).1]
    exact sub_nonpos.mpr hhit
  have hτs : τ ≤ s := csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inl ⟨hs,hsQ⟩)
  have hQ : q τ p ≤ 0 := boundedClosedExitTime_contact_of_closedPrefixEvent q T p hqc
    ((closedPrefixEvent_iff q T p hqc).mpr ⟨s,hs,hsQ⟩)
  have hτB : R - crossGapBarrierAmbient cut (p τ).val ≤ 0 :=
    (min_le_iff.mp hQ).resolve_right (not_le_of_gt (sub_pos.mpr (hHead τ hτs)))
  rw [crossGapBarrierAmbient_eq_crossGapBarrier cut _ (hp τ).1] at hτB
  exact sub_nonpos.mp hτB

/-- Probability of reaching the barrier level strictly before the head
reaches its lower threshold during the given horizon. -/
theorem crossGapExit_barrier_probability_le {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    (hx : x.val ∈ strictPositiveFiniteChamber N)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, (p t).val ∈ strictPositiveFiniteChamber N)
    (cut i : Fin N) (hLast : ∀ j < cut, j ≤ i) {R ε : ℝ} (hε : 0 < ε)
    (hHead : (N : ℝ) * ε ≤ x.val i) (hR : crossGapBarrier cut x ≤ R) (hRpos : 0 < R)
    (T : Time) :
    μ.toMeasure.real {p | ∃ s ≤ T, R ≤ crossGapBarrier cut (p s) ∧
      ∀ r ≤ s, (N : ℝ) * ε < (p r).val i} ≤
      (crossGapBarrier cut x + (cut.val : ℝ) / (2 * ε) * (T : ℝ)) / R := by
  let P := μ.toMeasure
  let Y (p : Path (WFin N)) := crossGapBarrier cut (p (crossGapExitTime cut i R ε T p))
  obtain ⟨hYi,hMean⟩ := crossGapExit_expectation_le hMP hx hStrict cut i hLast hε hHead hR T
  have hNonneg : 0 ≤ᵐ[P] Y := hStrict.mono fun p hp => crossGapBarrier_nonneg cut _ (hp _).1
  have hMarkov : R * P.real {p | R ≤ Y p} ≤ ∫ p, Y p ∂P :=
    mul_meas_ge_le_integral_of_nonneg hNonneg hYi R
  have hSub : ∀ᵐ p ∂P, (∃ s ≤ T, R ≤ crossGapBarrier cut (p s) ∧
      ∀ r ≤ s, (N : ℝ) * ε < (p r).val i) → R ≤ Y p := by
    filter_upwards [hStrict] with p hp h
    obtain ⟨s,hs,hh,hH⟩ := h
    exact crossGapBarrier_ge_at_exit_of_hit cut i R ε T p hp hs hh hH
  have hM : P.real {p | ∃ s ≤ T, R ≤ crossGapBarrier cut (p s) ∧
      ∀ r ≤ s, (N : ℝ) * ε < (p r).val i} ≤ P.real {p | R ≤ Y p} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hSub)
  exact hM.trans ((le_div_iff₀ hRpos).mpr (by rw [mul_comm]; exact hMarkov.trans hMean))

/-- The finite relative-gap estimate (119) and its multi-cut counterpart.
The index `i` is the final upper index and `cut` is the first lower index. -/
theorem crossGapExit_relativeGap_probability_le {η : ℝ} {x : WFin N}
    {μ : ProbabilityMeasure (Path (WFin N))} (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    (hx : x.val ∈ strictPositiveFiniteChamber N)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, (p t).val ∈ strictPositiveFiniteChamber N)
    (cut i : Fin N) (hi : i < cut) (hLast : ∀ j < cut, j ≤ i)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε)
    (hHead : (N : ℝ) * ε ≤ x.val i) (hR : crossGapBarrier cut x ≤ Real.log δ⁻¹) (T : Time) :
    μ.toMeasure.real {p | ∃ s ≤ T, 1 - (p s).val cut / (p s).val i ≤ δ ∧
      ∀ r ≤ s, (N : ℝ) * ε < (p r).val i} ≤
      (crossGapBarrier cut x + (cut.val : ℝ) / (2 * ε) * (T : ℝ)) / Real.log δ⁻¹ := by
  have hRpos : 0 < Real.log δ⁻¹ := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hδ hδ₁)
  apply le_trans _ (crossGapExit_barrier_probability_le hMP hx hStrict cut i hLast hε hHead hR hRpos T)
  apply ENNReal.toReal_mono (measure_ne_top μ.toMeasure _)
  apply measure_mono_ae
  filter_upwards [hStrict] with p hp hpGap
  obtain ⟨s,hs,hh,hH⟩ := hpGap
  exact ⟨s,hs,log_inv_le_crossGapBarrier_of_gap_le cut (p s) (hp s).1 hi le_rfl hh,hH⟩

/-- A strict positive start gives a strict positive canonical path on the
whole time axis, including its initial point. -/
theorem ae_strict_finiteMatrixSpectralPathLaw (η : ℝ) (x : WFin N)
    (hx : x.val ∈ strictPositiveFiniteChamber N) :
    ∀ᵐ p ∂(pointLaw (finiteMatrixSpectralPathFamily η N) x).toMeasure,
      ∀ t, (p t).val ∈ strictPositiveFiniteChamber N := by
  let U : Set (WFin N) := Subtype.val ⁻¹' strictPositiveFiniteChamber N
  have hU : IsOpen U := (isOpen_strictPositiveFiniteChamber N).preimage continuous_subtype_val
  have hMeas : MeasurableSet {p : Path (WFin N) | ∀ t, (p t).val ∈ strictPositiveFiniteChamber N} := by
    have he : {p : Path (WFin N) | ∀ t, (p t).val ∈ strictPositiveFiniteChamber N} =
        {p : Path (WFin N) | p 0 ∈ U} ∩ {p : Path (WFin N) | ∀ t > 0, p t ∈ U} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun h => ⟨h 0,fun t _ => h t⟩,?_⟩
      rintro ⟨h₀,hPositive⟩ t
      rcases eq_zero_or_pos t with rfl | ht
      · exact h₀
      · exact hPositive t ht
    rw [he]
    exact (hU.measurableSet.preimage (ContinuousMap.measurable_eval 0)).inter
      (measurableSet_pathStaysIn_open_positive_times hU)
  change ∀ᵐ p ∂finiteMatrixSpectralPathKernel η N x, ∀ t, (p t).val ∈ strictPositiveFiniteChamber N
  rw [finiteMatrixSpectralPathKernel_apply]
  apply (ae_map_iff (measurable_finiteMatrixSpectralPath_apply η x).aemeasurable hMeas).mpr
  filter_upwards [ae_finiteMatrixSpectralPath_persists_from_simple η x 0,
    ae_finiteMatrixSpectralPath_positive η x] with w hs hp t
  have hs₀ : StrictAnti (finiteMatrixSpectralPath η x w 0).val := by simpa using hx.1
  refine ⟨hs hs₀ t bot_le,?_⟩
  rcases eq_zero_or_pos t with rfl | ht
  · simpa using hx.2
  · exact hp t ht

/-- The canonical finite spectral law satisfies the relative-gap estimate
used for nonintersection from each strictly positive simple start. -/
theorem finiteMatrixSpectralPathKernel_relativeGap_probability_le (η : ℝ) (x : WFin N)
    (hx : x.val ∈ strictPositiveFiniteChamber N)
    (cut i : Fin N) (hi : i < cut) (hLast : ∀ j < cut, j ≤ i)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε)
    (hHead : (N : ℝ) * ε ≤ x.val i) (hR : crossGapBarrier cut x ≤ Real.log δ⁻¹) (T : Time) :
    (finiteMatrixSpectralPathKernel η N x).real {p | ∃ s ≤ T,
      1 - (p s).val cut / (p s).val i ≤ δ ∧ ∀ r ≤ s, (N : ℝ) * ε < (p r).val i} ≤
      (crossGapBarrier cut x + (cut.val : ℝ) / (2 * ε) * (T : ℝ)) / Real.log δ⁻¹ :=
  crossGapExit_relativeGap_probability_le (isFiniteSymmetricMartingaleProblem_finiteMatrixSpectralPath η x)
    hx (ae_strict_finiteMatrixSpectralPathLaw η x hx) cut i hi hLast hδ hδ₁ hε hHead hR T

private theorem measurableEmbedding_embedUnscaledPath_of_rank_pos {N : ℕ} (hN : 0 < N) :
    MeasurableEmbedding (@embedUnscaledPath N) := by
  let : PolishSpace (Path (WFin N)) := polishSpace_path (WFin N)
  let : PolishSpace (Path OmegaPlus) := polishSpace_path OmegaPlus
  apply measurable_embedUnscaledPath.measurableEmbedding
  intro p q he
  ext t i
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpq := congrArg (fun v : Path OmegaPlus => (particles (v t)).val i.val) he
  change (particles (embedUnscaled (p t))).val i = (particles (embedUnscaled (q t))).val i at hpq
  simp only [particle_embedUnscaled] at hpq
  exact (div_left_inj' hn).mp hpq




theorem scaledPathLaw_relativeGap_probability_le {η : ℝ} (F : FiniteSystem η) (n : ℕ)
    (x : WFin (n + 1)) (hx : x.val ∈ strictPositiveFiniteChamber (n + 1))
    (cut i : Fin (n + 1)) (hi : i < cut) (hLast : ∀ j < cut, j ≤ i)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε)
    (hHead : ε ≤ x.val i) (hR : crossGapBarrier cut x ≤ Real.log δ⁻¹) (T : Time) :
    (scaledPathLaw F n x).toMeasure.real {p | ∃ s ≤ T,
      1 - (particles (p s)).val cut.val / (particles (p s)).val i.val ≤ δ ∧
        ∀ r ≤ s, ε < (particles (p r)).val i.val} ≤
      (crossGapBarrier cut x + (cut.val : ℝ) / (2 * ε) * (T : ℝ)) / Real.log δ⁻¹ := by
  let y := multiplyFiniteRowByRank x
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hy : y.val ∈ strictPositiveFiniteChamber (n + 1) := by
    refine ⟨?_,fun j => mul_pos hN (hx.2 j)⟩
    intro j k hjk
    exact mul_lt_mul_of_pos_left (hx.1 hjk) hN
  have hBarrier : crossGapBarrier cut y = crossGapBarrier cut x := by
    rw [← crossGapBarrierAmbient_eq_crossGapBarrier cut y hy.1,
      ← crossGapBarrierAmbient_eq_crossGapBarrier cut x hx.1]
    exact crossGapBarrierAmbient_smul cut hx hN
  have hyHead : ((n + 1 : ℕ) : ℝ) * ε ≤ y.val i :=
    mul_le_mul_of_nonneg_left hHead hN.le
  have h := finiteMatrixSpectralPathKernel_relativeGap_probability_le η y hy cut i hi hLast
    hδ hδ₁ hε hyHead (hBarrier.symm ▸ hR) T
  have hLaw : scaledPathLaw F n x =
      (pointLaw (finiteMatrixSpectralPathFamily η (n + 1)) y).map embedUnscaledPath := by
    calc
      _ = scaledPathLaw F n (scaleFiniteRow y) :=
        congrArg (scaledPathLaw F n) (scale_multiplyFiniteRowByRank (Nat.succ_pos n) x).symm
      _ = _ := scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw η F n y
  rw [hLaw, ProbabilityMeasure.toMeasure_map, Measure.real,
    (measurableEmbedding_embedUnscaledPath_of_rank_pos (Nat.succ_pos n)).map_apply]
  have hEvent : embedUnscaledPath ⁻¹' {p : Path OmegaPlus | ∃ s ≤ T,
      1 - (particles (p s)).val cut.val / (particles (p s)).val i.val ≤ δ ∧
        ∀ r ≤ s, ε < (particles (p r)).val i.val} =
      {p : Path (WFin (n + 1)) | ∃ s ≤ T, 1 - (p s).val cut / (p s).val i ≤ δ ∧
        ∀ r ≤ s, ((n + 1 : ℕ) : ℝ) * ε < (p r).val i} := by
    ext p
    change (∃ s ≤ T,
      1 - (particles (embedUnscaled (p s))).val cut.val /
        (particles (embedUnscaled (p s))).val i.val ≤ δ ∧
        ∀ r ≤ s, ε < (particles (embedUnscaled (p r))).val i.val) ↔ _
    simp only [particle_embedUnscaled,div_div_div_cancel_right₀ hN.ne',lt_div_iff₀ hN,
      mul_comm ε (((n + 1 : ℕ) : ℝ)),Set.mem_ofPred_eq]
  rw [hEvent]
  change (finiteMatrixSpectralPathKernel η (n+1) y).real {p | ∃ s ≤ T,
    1 - (p s).val cut / (p s).val i ≤ δ ∧ ∀ r ≤ s, ((n + 1 : ℕ) : ℝ) * ε < (p r).val i} ≤ _
  simpa only [hBarrier] using h

end ISDE.Finite
