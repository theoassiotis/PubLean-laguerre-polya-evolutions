import ISDE.Characteristic.LocalResidualMartingales
import MatrixBougerol.RelativeNullAugmentation

/-! The closed-exit localizations of the residual and bracket identities in
arXiv:2408.00717v2, §4.2, are actual stopping times after adjoining ambient
measurable null sets to the canonical filtration. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation

/-- The relative null augmentation of the canonical enhanced path filtration
on the original measurable space. -/
abbrev augmentedPathFiltration (μ : Measure (Path OmegaPlus)) :=
  relativeFiltration μ pathFiltration

/-- For a finite-valued clock, Mathlib stopping is literal evaluation at the
minimum with the observation time. -/
theorem stoppedProcess_coeTime_apply {Ω E : Type*}
    (M : Time → Ω → E) (σ : Ω → Time) (t : Time) (w : Ω) :
    stoppedProcess M (fun p => (σ p : WithTop Time)) t w = M (min t (σ w)) w := by
  simp only [stoppedProcess, ← WithTop.coe_min,
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

private theorem martingale_relativeFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration Time mΩ)
    {M : Time → Ω → ℝ} (hM : Martingale M ℱ μ) :
    Martingale M (relativeFiltration μ ℱ) μ := by
  apply Finite.martingale_of_setIntegral_eq (relativeFiltration μ ℱ) M
    (stronglyAdapted_mono μ ℱ M hM.stronglyAdapted) hM.integrable
  intro s t hst A hA
  obtain ⟨_, B, hB, hEq⟩ := (measurableSet_relativeCompletion_iff μ (ℱ s) A).mp hA
  rw [setIntegral_congr_set hEq, setIntegral_congr_set hEq]
  exact (hM.setIntegral_eq hst hB).symm

/-- The checked residual paths may be chosen once for all finite sets of
labels and all their subsequent localizations. -/
theorem exists_augmentedResidualPathVersions {η : ℝ} {μ : Measure (Path OmegaPlus)}
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∃ J : ℕ → Path OmegaPlus → Path ℝ, (∀ i, Measurable (J i)) ∧
      ∀ᵐ p ∂μ, ∀ i t, J i p t = enhancedParticleResidual η i t p := by
  choose J hJ hEq using fun i => exists_enhancedParticleResidualVersion (μ := μ) η i hStrict
  exact ⟨J, hJ, ae_all_iff.mpr hEq⟩

/-- Actual exhausting stopping times for a common continuous residual family. -/
structure AugmentedResidualClocks (η : ℝ) (K : ℕ) (μ : Measure (Path OmegaPlus))
    (J : ℕ → Path OmegaPlus → Path ℝ) where
  R : ℕ → ℝ
  S : Path OmegaPlus → Path ℝ
  σ : ℕ → Path OmegaPlus → Time
  level_strictMono : StrictMono R
  level_tendsto : Tendsto R atTop atTop
  measurableSensor : Measurable S
  adaptedSensor : StronglyAdapted (augmentedPathFiltration μ) (fun t p => S p t)
  measurableResidual : ∀ i, Measurable (J i)
  adaptedResidual : ∀ i, StronglyAdapted (augmentedPathFiltration μ) (fun t p => J i p t)
  clock_eq : ∀ m p, σ m p = cappedUpwardHitTime (m : Time) (R m) (S p)
  isStoppingTime : ∀ m, IsStoppingTime (augmentedPathFiltration μ) (fun p => (σ m p : WithTop Time))
  clock_le_cap : ∀ m p, σ m p ≤ (m : Time)
  clock_monotone : ∀ p, Monotone (fun m => σ m p)
  clock_tendsto : ∀ p, Tendsto (fun m => σ m p) atTop atTop
  ae_clock_agreement : ∀ᵐ p ∂μ,
    (∀ i t, J i p t = enhancedParticleResidual η i t p) ∧
    (∀ t, S p t = residualTraceSize K (enhancedParticleResidual η) t p) ∧
    ∀ m, σ m p = boundedClosedExitTime (residualTraceSensor K (enhancedParticleResidual η) (R m))
        (m : Time) p
  stoppedResidual_martingale : ∀ m i, i < K →
    Martingale (stoppedProcess (fun t p => J i p t) (fun p => (σ m p : WithTop Time)))
      (augmentedPathFiltration μ) μ
  stoppedProduct_martingale : ∀ m i j, i < K → j < K →
    Martingale (stoppedProcess (compensatedResidualProduct (fun i t p => J i p t) i j)
      (fun p => (σ m p : WithTop Time))) (augmentedPathFiltration μ) μ

/-- Replace the raw capped exits by actual stopping times in the relative
null augmentation. The initial trace may be unbounded. -/
theorem exists_augmentedResidualClocks_of_versions
    {η : ℝ} {K : ℕ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (R : ℕ → ℝ) (hR : StrictMono R) (hRInf : Tendsto R atTop atTop)
    (hMart : ∀ m i, i < K → Martingale (Finite.closedExitStopped
      (residualTraceSensor K (enhancedParticleResidual η) (R m)) (m:Time)
      (enhancedParticleResidual η i)) pathFiltration μ)
    (hProdMart : ∀ m i j, i < K → j < K → Martingale (Finite.closedExitStopped
      (residualTraceSensor K (enhancedParticleResidual η) (R m)) (m:Time)
      (compensatedResidualProduct (enhancedParticleResidual η) i j)) pathFiltration μ)
    (J : ℕ → Path OmegaPlus → Path ℝ) (hJ : ∀ i, Measurable (J i))
    (hJeq : ∀ᵐ p ∂μ, ∀ i t, J i p t = enhancedParticleResidual η i t p) :
    ∃ L : AugmentedResidualClocks η K μ J, L.R = R := by
  let Y := enhancedParticleResidual η
  have hYa (i : ℕ) : StronglyAdapted pathFiltration (Y i) :=
    stronglyAdapted_enhancedParticleResidual η i
  have hYc : ∀ᵐ p ∂μ, ∀ i, Continuous (fun t => Y i t p) := by
    filter_upwards [hJeq] with p hp i
    have hFun : (fun t => Y i t p) = ⇑(J i p) := funext fun t => (hp i t).symm
    rw [hFun]
    exact (J i p).continuous
  obtain ⟨S, hSm, hSeq⟩ := exists_residualTraceSizeVersion (μ := μ) K Y hYa
    (hYc.mono fun _ hp i _ => hp i)
  have hSa : StronglyAdapted (augmentedPathFiltration μ) (fun t p => S p t) := by
    apply stronglyAdapted_of_measurable_modifications μ pathFiltration
    · exact fun t => (ContinuousMap.measurable_eval t).comp hSm
    · intro t
      refine ⟨residualTraceSize K Y t, ?_, hSeq.mono fun _ hp => hp t⟩
      have h := (stronglyAdapted_residualTraceSensor K Y hYa 0 t).neg
      change StronglyMeasurable[pathFiltration t] (fun p => -(0 - residualTraceSize K Y t p)) at h
      simpa only [zero_sub, neg_neg] using h
  have hJa (i : ℕ) : StronglyAdapted (augmentedPathFiltration μ) (fun t p => J i p t) :=
    stronglyAdapted_of_measurable_modifications μ pathFiltration _
      (fun t => (ContinuousMap.measurable_eval t).comp (hJ i))
      (fun t => ⟨Y i t, hYa i t, hJeq.mono fun _ hp => hp i t⟩)
  let σ (m : ℕ) (p : Path OmegaPlus) := cappedUpwardHitTime (m : Time) (R m) (S p)
  have hσ (m : ℕ) : IsStoppingTime (augmentedPathFiltration μ) (fun p => (σ m p : WithTop Time)) :=
    isStoppingTime_cappedUpwardHitTime (augmentedPathFiltration μ) S hSa (m : Time) (R m)
  have hRaw : ∀ᵐ p ∂μ, ∀ m, σ m p =
      boundedClosedExitTime (residualTraceSensor K Y (R m)) (m : Time) p :=
    hSeq.mono fun p hp m => (rawResidualClock_eq_cappedUpwardHitTime K Y p (S p) hp _ _).symm
  have hTransfer (m : ℕ) (M Z : Time → Path OmegaPlus → ℝ)
      (hZa : StronglyAdapted (augmentedPathFiltration μ) Z)
      (hZc : ∀ p, Continuous (fun t => Z t p))
      (hMZ : ∀ᵐ p ∂μ, ∀ t, M t p = Z t p)
      (hM : Martingale (Finite.closedExitStopped (residualTraceSensor K Y (R m)) (m : Time) M)
        pathFiltration μ) :
      Martingale (stoppedProcess Z (fun p => (σ m p : WithTop Time)))
        (augmentedPathFiltration μ) μ := by
    let q := residualTraceSensor K Y (R m)
    have hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
      hYc.mono fun p hp => continuous_residualTraceSensor K Y p (fun i _ => hp i) (R m)
    have hMc : ∀ᵐ p ∂μ, Continuous (fun t => M t p) := by
      filter_upwards [hMZ] with p hp
      simpa only [hp] using hZc p
    have hEq : ∀ᵐ p ∂μ, ∀ t, Finite.closedExitStopped q (m : Time) M t p =
        stoppedProcess Z (fun p => (σ m p : WithTop Time)) t p := by
      filter_upwards [Finite.ae_closedExitStopped_eq q (m : Time) hqc M hMc, hRaw, hMZ]
        with p hp hClock hEval t
      rw [hp t, stoppedProcess_coeTime_apply, hClock m, hEval]
    exact (martingale_relativeFiltration pathFiltration hM).congr
      (hZa.stoppedProcess hZc (hσ m)) (fun t => hEq.mono fun _ hp => hp t)
  refine ⟨{
    R := R
    S := S
    σ := σ
    level_strictMono := hR
    level_tendsto := hRInf
    measurableSensor := hSm
    adaptedSensor := hSa
    measurableResidual := hJ
    adaptedResidual := hJa
    clock_eq := fun _ _ => rfl
    isStoppingTime := hσ
    clock_le_cap := fun m p => cappedUpwardHitTime_le_cap (m : Time) (R m) (S p)
    clock_monotone := ?_
    clock_tendsto := fun p => tendsto_atTop_cappedUpwardHitTime (S p) hRInf tendsto_natCast_atTop_atTop
    ae_clock_agreement := ?_
    stoppedResidual_martingale := ?_
    stoppedProduct_martingale := ?_ }, rfl⟩
  · intro p m n hmn
    calc
      σ m p ≤ cappedUpwardHitTime (n : Time) (R m) (S p) := by
        rw [show σ m p = cappedUpwardHitTime (m : Time) (R m) (S p) from rfl,
          cappedUpwardHitTime_prefix _ _ (Nat.cast_le.mpr hmn)]
        exact min_le_right _ _
      _ ≤ σ n p := monotone_cappedUpwardHitTime _ _ (hR.monotone hmn)
  · exact hJeq.and (hSeq.and hRaw)
  · intro m i hi
    exact hTransfer m (Y i) (fun t p => J i p t) (hJa i) (fun p => (J i p).continuous)
      (hJeq.mono fun _ hp t => (hp i t).symm) (hMart m i hi)
  · intro m i j hi hj
    let Z (k : ℕ) (t : Time) (p : Path OmegaPlus) := J k p t
    have hB : StronglyAdapted (augmentedPathFiltration μ) (enhancedParticleBracket i j) :=
      stronglyAdapted_mono μ pathFiltration _ (stronglyAdapted_enhancedParticleBracket i j)
    have hZa : StronglyAdapted (augmentedPathFiltration μ) (compensatedResidualProduct Z i j) :=
      fun t => ((hJa i t).mul (hJa j t)).sub (hB t)
    apply hTransfer m (compensatedResidualProduct Y i j) (compensatedResidualProduct Z i j)
      hZa (fun p => continuous_compensatedResidualProduct Z i j p (J i p).continuous (J j p).continuous)
      _ (hProdMart m i j hi hj)
    filter_upwards [hJeq] with p hp t
    simp only [compensatedResidualProduct, Z, Y, hp]

/-- The strict deterministic-start localization also records that every
selected cutoff bounds the initial trace. -/
structure AugmentedResidualLocalization (η : ℝ) (K : ℕ) (μ : Measure (Path OmegaPlus))
    (J : ℕ → Path OmegaPlus → Path ℝ) extends AugmentedResidualClocks η K μ J where
  initial_trace : ∀ᵐ p ∂μ, ∀ m, (gamma (p 0) : ℝ) ≤ R m

theorem AugmentedResidualLocalization.ae_agreement
    {η : ℝ} {K : ℕ} {μ : Measure (Path OmegaPlus)} {J : ℕ → Path OmegaPlus → Path ℝ}
    (L : AugmentedResidualLocalization η K μ J) :
    ∀ᵐ p ∂μ,
      (∀ i t, J i p t = enhancedParticleResidual η i t p) ∧
      (∀ t, L.S p t = residualTraceSize K (enhancedParticleResidual η) t p) ∧
      ∀ m, (gamma (p 0) : ℝ) ≤ L.R m ∧
        L.σ m p = boundedClosedExitTime (residualTraceSensor K (enhancedParticleResidual η) (L.R m))
          (m : Time) p := by
  filter_upwards [L.ae_clock_agreement, L.initial_trace] with p hp hInit
  exact ⟨hp.1,hp.2.1,fun m => ⟨hInit m,hp.2.2 m⟩⟩

theorem exists_augmentedResidualLocalization_of_versions
    {η : ℝ} {K : ℕ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (hLocal : HasLocalResidualMartingales η K μ)
    (J : ℕ → Path OmegaPlus → Path ℝ) (hJ : ∀ i, Measurable (J i))
    (hJeq : ∀ᵐ p ∂μ, ∀ i t, J i p t = enhancedParticleResidual η i t p) :
    Nonempty (AugmentedResidualLocalization η K μ J) := by
  obtain ⟨R, hR, hInf, hInit, hM, hV⟩ := hLocal
  obtain ⟨L,hL⟩ := exists_augmentedResidualClocks_of_versions R hR hInf hM hV J hJ hJeq
  exact ⟨⟨L,hL.symm ▸ hInit.mono fun _ hp => hp.1⟩⟩

/-- A strictly ordered canonical path law with the checked residual
identities has continuous adapted residuals and an exhausting sequence of
actual stopping times for every fixed finite prefix. -/
theorem exists_augmentedResidualLocalization
    {η : ℝ} {K : ℕ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (hLocal : HasLocalResidualMartingales η K μ)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∃ J, Nonempty (AugmentedResidualLocalization η K μ J) := by
  obtain ⟨J, hJ, hEq⟩ := exists_augmentedResidualPathVersions hStrict
  exact ⟨J, exists_augmentedResidualLocalization_of_versions hLocal J hJ hEq⟩

end ISDE
