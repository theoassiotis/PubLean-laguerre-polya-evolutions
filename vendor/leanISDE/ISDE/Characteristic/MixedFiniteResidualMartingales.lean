import ISDE.Characteristic.LocalResidualMartingales
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Finite stopped residual martingales under random initial rows for
arXiv:2408.00717v2, §4.2. Integrability of the original finite drift,
available from its SDE law, gives continuity even for closed-chamber starts. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

private theorem measurableSet_finiteDriftRate_on_integerHorizon {N : ℕ}
    (η : ℝ) (i : Fin N) (m : ℕ) :
    MeasurableSet {p : Path (WFin N) |
      IntervalIntegrable (Finite.finiteDriftRate η i p) volume 0 (m : ℝ)} := by
  have he : {p : Path (WFin N) | IntervalIntegrable (Finite.finiteDriftRate η i p) volume 0 (m : ℝ)} =
      {p | ∫⁻ r in Ioc (0 : ℝ) (m : ℝ), ‖Finite.finiteDriftRate η i p r‖ₑ < ∞} := by
    ext p
    change IntervalIntegrable (Finite.finiteDriftRate η i p) volume 0 (m : ℝ) ↔ _
    rw [intervalIntegrable_iff, uIoc_of_le (Nat.cast_nonneg m), IntegrableOn, Integrable,
      hasFiniteIntegral_iff_enorm]
    exact and_iff_right ((Finite.measurable_uncurry_finiteDriftRate η i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [he]
  exact measurableSet_lt (Finite.measurable_uncurry_finiteDriftRate η i).enorm.lintegral_prod_right'
    measurable_const

private theorem finiteDriftRate_intervalIntegrable_of_integerHorizons
    {η : ℝ} {N : ℕ} (p : Path (WFin N)) (i : Fin N)
    (h : ∀ m : ℕ, IntervalIntegrable (Finite.finiteDriftRate η i p) volume 0 (m : ℝ))
    (a b : ℝ) : IntervalIntegrable (Finite.finiteDriftRate η i p) volume a b := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max |a| |b|)
  have hn : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
  have hNeg : IntervalIntegrable (Finite.finiteDriftRate η i p) volume (-(m : ℝ)) 0 := by
    apply (intervalIntegrable_const (c := finiteDrift η i (p 0))).congr
    intro r hr
    rw [uIoc_of_le hn] at hr
    simp only [Finite.finiteDriftRate, Real.toNNReal_of_nonpos hr.2]
  apply (hNeg.trans (h m)).mono_set
  rw [uIcc_of_le (hn.trans (Nat.cast_nonneg m))]
  apply uIcc_subset_Icc
  · exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  · exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private theorem ae_finiteDriftRate_intervalIntegrable_finiteLaw {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) :
    ∀ᵐ p ∂(F.law n x).toMeasure, ∀ (i : Fin (n+1)) (a b : ℝ),
      IntervalIntegrable (Finite.finiteDriftRate η i p) volume a b := by
  obtain ⟨μ, hμ, _, _, _, _, _, hEq⟩ := (F.spec n x).2
  have hMap : μ.toMeasure.map Prod.fst = (F.law n x).toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hμ
  rw [← hMap]
  apply ae_all_iff.mpr
  intro i
  apply Finite.ae_finiteDriftRate_intervalIntegrable_map Prod.fst measurable_fst η i
  filter_upwards [hEq] with w hw a b
  apply finiteDriftRate_intervalIntegrable_of_integerHorizons w.1 i _ a b
  intro m
  have h := (hw i (m : Time)).1
  rw [NNReal.coe_natCast] at h
  change IntervalIntegrable (fun r : ℝ => finiteDrift η i (w.1 r.toNNReal)) volume 0 (m : ℝ)
  exact h

theorem measurableSet_finiteEmbeddedPaths_withDriftIntervalIntegrable (η : ℝ) (n : ℕ) :
    MeasurableSet {p : Path OmegaPlus | embedPath (takeFinitePath (n+1) p) = p ∧
      ∀ (i : Fin (n+1)) (a b : ℝ),
        IntervalIntegrable (Finite.finiteDriftRate η i (takeFinitePath (n+1) p)) volume a b} := by
  refine (isClosed_eq (continuous_embedPath.comp (continuous_takeFinitePath _))
    continuous_id).measurableSet.inter ?_
  have he : {p : Path OmegaPlus | ∀ (i : Fin (n+1)) (a b : ℝ),
      IntervalIntegrable (Finite.finiteDriftRate η i (takeFinitePath (n+1) p)) volume a b} =
      ⋂ i : Fin (n+1), ⋂ m : ℕ, {p : Path OmegaPlus |
        IntervalIntegrable (Finite.finiteDriftRate η i (takeFinitePath (n+1) p)) volume 0 (m : ℝ)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i m => h i 0 (m : ℝ), fun h i a b =>
      finiteDriftRate_intervalIntegrable_of_integerHorizons (takeFinitePath (n+1) p) i (h i) a b⟩
  change MeasurableSet {p : Path OmegaPlus | ∀ (i : Fin (n+1)) (a b : ℝ),
    IntervalIntegrable (Finite.finiteDriftRate η i (takeFinitePath (n+1) p)) volume a b}
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun m =>
    (continuous_takeFinitePath _).measurable (measurableSet_finiteDriftRate_on_integerHorizon η i m)

/-- The finite enhanced law lies on exact embeddings with locally integrable
finite-coordinate drifts, for every initial row of the closed chamber. -/
theorem ae_scaledPathLaw_exactImage_driftIntervalIntegrable {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) :
    ∀ᵐ p ∂(scaledPathLaw F n x).toMeasure, embedPath (takeFinitePath (n+1) p) = p ∧
      ∀ (i : Fin (n+1)) (a b : ℝ),
        IntervalIntegrable (Finite.finiteDriftRate η i (takeFinitePath (n+1) p)) volume a b := by
  rw [scaledPathLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_embedPath.aemeasurable
    (measurableSet_finiteEmbeddedPaths_withDriftIntervalIntegrable η n)).mpr
  filter_upwards [ae_finiteDriftRate_intervalIntegrable_finiteLaw F n x] with p hp
  simp only [takeFinitePath_embedPath]
  exact ⟨True.intro,hp⟩

/-- Both parts of the finite support event pass to arbitrary initial mixes. -/
theorem ae_mixedFinitePath_exactImage_driftIntervalIntegrable {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (K : Kernel (WFin (n+1)) (Path OmegaPlus))
    (hK : ∀ x, K x = (scaledPathLaw F n x).toMeasure) (ρ : Measure (WFin (n+1))) :
    ∀ᵐ p ∂(K ∘ₘ ρ), embedPath (takeFinitePath (n+1) p) = p ∧
      ∀ (i : Fin (n+1)) (a b : ℝ),
        IntervalIntegrable (Finite.finiteDriftRate η i (takeFinitePath (n+1) p)) volume a b := by
  exact Measure.ae_comp_of_ae_ae (measurableSet_finiteEmbeddedPaths_withDriftIntervalIntegrable η n)
    (Eventually.of_forall fun x => (hK x).symm ▸ ae_scaledPathLaw_exactImage_driftIntervalIntegrable F n x)

/-- The original finite residual is continuous when its drift primitive is
locally integrable. The padded residuals outside the level are zero. -/
theorem continuous_finiteEmbeddedResidual_of_driftIntervalIntegrable (η : ℝ) (n i : ℕ) (p : Path OmegaPlus)
    (hp : ∀ (j : Fin (n+1)) (a b : ℝ),
      IntervalIntegrable (Finite.finiteDriftRate η j (takeFinitePath (n+1) p)) volume a b) :
    Continuous (fun t => finiteEmbeddedResidual η n i t p) := by
  by_cases hi : i < n + 1
  · let j : Fin (n + 1) := ⟨i,hi⟩
    let Z := takeFinitePath (n+1) p
    have hc : Continuous (fun t => (Z t).val j) :=
      ((continuous_apply j).comp continuous_subtype_val).comp Z.continuous
    have hI : Continuous (fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ), Finite.finiteDriftRate η j Z r) :=
      (intervalIntegral.continuous_primitive (hp j) 0).comp continuous_subtype_val
    have he : (fun t => finiteEmbeddedResidual η n i t p) =
        ((fun t : Time => (Z t).val j) - fun _ : Time => (Z 0).val j) -
          fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ), Finite.finiteDriftRate η j Z r := by
      funext t
      simp only [finiteEmbeddedResidual, dite_eq_left hi, Finite.finiteParticleResidual,
        Pi.sub_apply, j, Z]
    rw [he]
    exact (hc.sub continuous_const).sub hI
  · simp only [finiteEmbeddedResidual, dite_eq_right hi]
    exact continuous_const


/-- The literal capped clock is already zero if the initial enhanced trace
is at least the threshold. -/
theorem rawResidualTraceClock_eq_zero_of_initialTrace_ge
    (K : ℕ) (Y : ℕ → Time → Path OmegaPlus → ℝ) (R : ℝ) (T : Time) (p : Path OmegaPlus)
    (hR : R ≤ (gamma (p 0) : ℝ)) :
    boundedClosedExitTime (residualTraceSensor K Y R) T p = 0 := by
  apply le_antisymm _ bot_le
  unfold boundedClosedExitTime
  apply csInf_le ⟨0, fun _ _ => bot_le⟩
  exact Or.inl ⟨bot_le, sub_nonpos.mpr (hR.trans (le_max_right _ _))⟩

private theorem ae_scaledPathLaw_initial_of_row {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) :
    ∀ᵐ p ∂(scaledPathLaw F n x).toMeasure, p 0 = embedScaled x := by
  rw [scaledPathLaw, ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff measurable_embedPath.aemeasurable
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet).mpr ?_
  filter_upwards [(F.spec n x).1] with p hp
  change embedScaled (p 0) = embedScaled x
  exact congrArg (fun y : WFin (n+1) => embedScaled y) hp.1

private theorem finiteCompensatedProduct_zero (η : ℝ) (n i j : ℕ) (p : Path OmegaPlus) :
    compensatedResidualProduct (finiteEmbeddedResidual η n) i j 0 p = 0 := by
  simp [compensatedResidualProduct, enhancedParticleBracket]

private theorem stoppedEmbeddedResiduals_grid_martingale_point {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) (K : ℕ) (R : ℝ) (hR : 0 ≤ R) (T : Time)
    (i j : ℕ) (hiN : i < n+1) (hjN : j < n+1) :
    let μ := (scaledPathLaw F n x).toMeasure
    let Y := finiteEmbeddedResidual η n
    let q := residualTraceSensor K Y R
    Martingale (Finite.closedExitStopped q T (Y i)) pathFiltration μ ∧
      Martingale (Finite.closedExitStopped q T (compensatedResidualProduct Y i j)) pathFiltration μ := by
  let μ := (scaledPathLaw F n x).toMeasure
  let Y := finiteEmbeddedResidual η n
  let V := compensatedResidualProduct Y i j
  let q := residualTraceSensor K Y R
  let τ := boundedClosedExitTime q T
  have hYa (k : ℕ) : StronglyAdapted pathFiltration (Y k) :=
    stronglyAdapted_finiteEmbeddedResidual η n k
  have hVa : StronglyAdapted pathFiltration V := stronglyAdapted_compensatedResidualProduct Y hYa i j
  have hqa : StronglyAdapted pathFiltration q := stronglyAdapted_residualTraceSensor K Y hYa R
  have hYc : ∀ᵐ p ∂μ, ∀ k, Continuous (fun t => Y k t p) :=
    (ae_scaledPathLaw_exactImage_driftIntervalIntegrable F n x).mono fun p hp k =>
      continuous_finiteEmbeddedResidual_of_driftIntervalIntegrable η n k p hp.2
  have hVc : ∀ᵐ p ∂μ, Continuous (fun t => V t p) :=
    hYc.mono fun p hp => continuous_compensatedResidualProduct Y i j p (hp i) (hp j)
  have hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    hYc.mono fun p hp => continuous_residualTraceSensor K Y p (fun k _ => hp k) R
  change Martingale (Finite.closedExitStopped q T (Y i)) pathFiltration μ ∧
    Martingale (Finite.closedExitStopped q T V) pathFiltration μ
  by_cases hStart : (gamma (embedScaled x) : ℝ) ≤ R
  · have hBound : ∀ᵐ p ∂μ, ∀ r ≤ τ p,
        ∀ k < n + 1, ‖(particles (p r)).val k‖ ≤ (R.toNNReal : ℝ) := by
      filter_upwards [hYc, ae_scaledPathLaw_initial_of_row F n x] with p hp h0 r hr k _
      rw [Real.coe_toNNReal _ hR]
      have hTrace := residualTraceSize_bounds K Y p (fun k _ => hp k)
        (fun k _ => finiteEmbeddedResidual_zero η n k p) (h0.symm ▸ hStart) T r hr
      exact (norm_particle_le_trace (p r) k).trans hTrace.2
    have hFinite := scaledPathLaw_stoppedEmbeddedResiduals_setIntegral_eq F n x q hqa hqc T R.toNNReal
      hBound i j hiN hjN
    exact ⟨martingale_closedExitStopped_of_raw q hqa hqc T (Y i) (hYa i)
      (hYc.mono fun _ h => h i) hFinite.1.1 hFinite.1.2,
      martingale_closedExitStopped_of_raw q hqa hqc T V hVa hVc hFinite.2.1 hFinite.2.2⟩
  · have hZero : ∀ᵐ p ∂μ, τ p = 0 := by
      filter_upwards [ae_scaledPathLaw_initial_of_row F n x] with p hp
      exact rawResidualTraceClock_eq_zero_of_initialTrace_ge K Y R T p (hp.symm ▸ (le_of_not_ge hStart))
    have hLift (M : Time → Path OmegaPlus → ℝ) (hMa : StronglyAdapted pathFiltration M)
        (hMc : ∀ᵐ p ∂μ, Continuous (fun t => M t p)) (h0 : ∀ p, M 0 p = 0) :
        Martingale (Finite.closedExitStopped q T M) pathFiltration μ := by
      apply (martingale_const pathFiltration μ (0 : ℝ)).congr
        (Finite.stronglyAdapted_closedExitStopped pathFiltration q hqa T M hMa)
      intro t
      filter_upwards [hZero, Finite.ae_closedExitStopped_eq q T hqc M hMc] with p hz he
      rw [he t, show boundedClosedExitTime q T p = 0 from hz, min_zero, h0]
    exact ⟨hLift (Y i) (hYa i) (hYc.mono fun _ h => h i) (finiteEmbeddedResidual_zero η n i),
      hLift V hVa hVc (finiteCompensatedProduct_zero η n i j)⟩

private theorem martingale_mixture_of_ae {E : Type*} [MeasurableSpace E]
    (J : Kernel E (Path OmegaPlus)) [IsMarkovKernel J] (ρ : ProbabilityMeasure E)
    (M : Time → Path OmegaPlus → ℝ) (hMa : StronglyAdapted pathFiltration M)
    (hMi : ∀ t, Integrable (M t) (J ∘ₘ ρ.toMeasure))
    (hPoint : ∀ᵐ x ∂ρ.toMeasure, Martingale M pathFiltration (J x)) :
    Martingale M pathFiltration (J ∘ₘ ρ.toMeasure) := by
  apply Finite.martingale_of_setIntegral_eq pathFiltration M hMa hMi
  intro s t hst A hA
  have hA' : MeasurableSet A := pathFiltration.le s _ hA
  have he (u : Time) : (∫ p in A, M u p ∂(J ∘ₘ ρ.toMeasure)) =
      ∫ x, (∫ p in A, M u p ∂J x) ∂ρ.toMeasure := by
    rw [Measure.comp_eq_comp_const_apply]
    have hi := (hMi u).integrableOn (s := A)
    rw [Measure.comp_eq_comp_const_apply] at hi
    simpa only [Kernel.const_apply] using
      Kernel.setIntegral_comp (κ := Kernel.const Unit ρ.toMeasure) (η := J) (a := ()) hA' hi
  rw [he, he]
  apply integral_congr_ae
  exact hPoint.mono fun _ hx => (hx.setIntegral_eq hst hA).symm

/-- In the mixture of finite laws, the actual grid-stopped observable
versions are martingales and agree simultaneously with the literal stopped
observables. Both literal observables have the stated uniform bounds. -/
theorem mixedFinite_stoppedEmbeddedResiduals {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (J : Kernel (WFin (n+1)) (Path OmegaPlus)) [IsMarkovKernel J]
    (hJ : ∀ x, J x = (scaledPathLaw F n x).toMeasure) (ρ : ProbabilityMeasure (WFin (n+1)))
    (K : ℕ) (R : ℝ) (hR : 0 ≤ R) (T : Time)
    (i j : ℕ) (hi : i < K) (hj : j < K) (hiN : i < n+1) (hjN : j < n+1) :
    let μ := J ∘ₘ ρ.toMeasure
    let Y := finiteEmbeddedResidual η n
    let q := residualTraceSensor K Y R
    let τ := boundedClosedExitTime q T
    let V := compensatedResidualProduct Y i j
    let M := Finite.closedExitStopped q T (Y i)
    let N := Finite.closedExitStopped q T V
    (Martingale M pathFiltration μ ∧ Martingale N pathFiltration μ) ∧
      ∀ᵐ p ∂μ, ∀ t,
        (M t p = Y i (min t (τ p)) p ∧ N t p = V (min t (τ p)) p) ∧
        (‖Y i (min t (τ p)) p‖ ≤ R ∧ ‖V (min t (τ p)) p‖ ≤ R^2 * (1 + (T : ℝ))) := by
  let μ := J ∘ₘ ρ.toMeasure
  let Y := finiteEmbeddedResidual η n
  let q := residualTraceSensor K Y R
  let τ := boundedClosedExitTime q T
  let V := compensatedResidualProduct Y i j
  let M := Finite.closedExitStopped q T (Y i)
  let N := Finite.closedExitStopped q T V
  have hYa (k : ℕ) : StronglyAdapted pathFiltration (Y k) := stronglyAdapted_finiteEmbeddedResidual η n k
  have hVa : StronglyAdapted pathFiltration V := stronglyAdapted_compensatedResidualProduct Y hYa i j
  have hqa : StronglyAdapted pathFiltration q := stronglyAdapted_residualTraceSensor K Y hYa R
  have hYc : ∀ᵐ p ∂μ, ∀ k, Continuous (fun t => Y k t p) :=
    (ae_mixedFinitePath_exactImage_driftIntervalIntegrable F n J hJ ρ.toMeasure).mono fun p hp k =>
      continuous_finiteEmbeddedResidual_of_driftIntervalIntegrable η n k p hp.2
  have hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    hYc.mono fun p hp => continuous_residualTraceSensor K Y p (fun k _ => hp k) R
  have hVc : ∀ᵐ p ∂μ, Continuous (fun t => V t p) :=
    hYc.mono fun p hp => continuous_compensatedResidualProduct Y i j p (hp i) (hp j)
  have hEqM := Finite.ae_closedExitStopped_eq q T hqc (Y i) (hYc.mono fun _ h => h i)
  have hEqN := Finite.ae_closedExitStopped_eq q T hqc V hVc
  have hA : ∀ᵐ p ∂μ, ∀ t,
        (M t p = Y i (min t (τ p)) p ∧ N t p = V (min t (τ p)) p) ∧
        (‖Y i (min t (τ p)) p‖ ≤ R ∧ ‖V (min t (τ p)) p‖ ≤ R^2 * (1 + (T : ℝ))) := by
    filter_upwards [hYc, hEqM, hEqN] with p hp hM hN t
    refine ⟨⟨hM t,hN t⟩,?_⟩
    by_cases h₀ : (gamma (p 0) : ℝ) ≤ R
    · let r := min t (τ p)
      have hr : r ≤ τ p := min_le_right _ _
      have hrT : r ≤ T := hr.trans (boundedClosedExitTime_le q T p)
      have hTrace (u : Time) (hu : u ≤ τ p) := residualTraceSize_bounds K Y p (fun k _ => hp k)
        (fun k _ => finiteEmbeddedResidual_zero η n k p) h₀ T u hu
      have hProd : ‖Y i r p * Y j r p‖ ≤ R^2 := by
        rw [norm_mul, pow_two]
        exact mul_le_mul ((hTrace r hr).1 i hi) ((hTrace r hr).1 j hj) (norm_nonneg _) hR
      have hBracket := norm_enhancedParticleBracket_le_of_trace_bound i j p r
        (fun u hu => (hTrace u (hu.trans hr)).2)
      refine ⟨(hTrace r hr).1 i hi, (norm_sub_le _ _).trans ?_⟩
      calc
        _ ≤ R^2 + R^2 * (T : ℝ) :=
          add_le_add hProd (hBracket.trans (mul_le_mul_of_nonneg_left
            (NNReal.coe_le_coe.mpr hrT) (sq_nonneg R)))
        _ = _ := by ring
    · have hz : τ p = 0 :=
        rawResidualTraceClock_eq_zero_of_initialTrace_ge K Y R T p (le_of_not_ge h₀)
      rw [hz,min_zero]
      have hV0 : V 0 p = 0 := finiteCompensatedProduct_zero η n i j p
      rw [hV0, norm_zero]
      exact ⟨by simpa only [Y, finiteEmbeddedResidual_zero, norm_zero] using hR, by positivity⟩
  have hMa := Finite.stronglyAdapted_closedExitStopped pathFiltration q hqa T (Y i) (hYa i)
  have hNa := Finite.stronglyAdapted_closedExitStopped pathFiltration q hqa T V hVa
  have hMi (t : Time) : Integrable (M t) μ := by
    apply (integrable_const R).mono' ((hMa t).mono (pathFiltration.le t)).aestronglyMeasurable
    filter_upwards [hA] with p hp
    change ‖M t p‖ ≤ R
    rw [(hp t).1.1]
    exact (hp t).2.1
  have hNi (t : Time) : Integrable (N t) μ := by
    apply (integrable_const (R^2 * (1 + (T : ℝ)))).mono'
      ((hNa t).mono (pathFiltration.le t)).aestronglyMeasurable
    filter_upwards [hA] with p hp
    change ‖N t p‖ ≤ R^2 * (1 + (T : ℝ))
    rw [(hp t).1.2]
    exact (hp t).2.2
  have hP (x : WFin (n+1)) : Martingale M pathFiltration (J x) ∧ Martingale N pathFiltration (J x) :=
    (hJ x).symm ▸ stoppedEmbeddedResiduals_grid_martingale_point F n x K R hR T i j hiN hjN
  exact ⟨⟨martingale_mixture_of_ae J ρ M hMa hMi (Eventually.of_forall fun x => (hP x).1),
    martingale_mixture_of_ae J ρ N hNa hNi (Eventually.of_forall fun x => (hP x).2)⟩, hA⟩

/-- The raw stopped observables satisfy the deterministic past-event
identities needed to pass to the scaling limit. -/
theorem mixedFinite_stoppedEmbeddedResiduals_setIntegral_eq {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (J : Kernel (WFin (n+1)) (Path OmegaPlus)) [IsMarkovKernel J]
    (hJ : ∀ x, J x = (scaledPathLaw F n x).toMeasure) (ρ : ProbabilityMeasure (WFin (n+1)))
    (K : ℕ) (R : ℝ) (hR : 0 ≤ R) (T : Time)
    (i j : ℕ) (hi : i < K) (hj : j < K) (hiN : i < n+1) (hjN : j < n+1) :
    let μ := J ∘ₘ ρ.toMeasure
    let Y := finiteEmbeddedResidual η n
    let τ := boundedClosedExitTime (residualTraceSensor K Y R) T
    let U (t : Time) (p : Path OmegaPlus) := Y i (min t (τ p)) p
    let V (t : Time) (p : Path OmegaPlus) := compensatedResidualProduct Y i j (min t (τ p)) p
    (((∀ t, Integrable (U t) μ) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
        (∫ p in A, U t p ∂μ) = ∫ p in A, U s p ∂μ) ∧
      ((∀ t, Integrable (V t) μ) ∧
        ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
          (∫ p in A, V t p ∂μ) = ∫ p in A, V s p ∂μ)) ∧
      ∀ᵐ p ∂μ, ∀ t, ‖U t p‖ ≤ R ∧ ‖V t p‖ ≤ R^2 * (1 + (T : ℝ)) := by
  let μ := J ∘ₘ ρ.toMeasure
  obtain ⟨⟨hM, hN⟩, ha⟩ :=
    mixedFinite_stoppedEmbeddedResiduals F n J hJ ρ K R hR T i j hi hj hiN hjN
  have hTransfer (M U : Time → Path OmegaPlus → ℝ) (hM : Martingale M pathFiltration μ)
      (hEq : ∀ᵐ p ∂μ, ∀ t, M t p = U t p) :
      (∀ t, Integrable (U t) μ) ∧
        ∀ s t, s ≤ t → ∀ A : Set (Path OmegaPlus), MeasurableSet[pathFiltration s] A →
          (∫ p in A, U t p ∂μ) = ∫ p in A, U s p ∂μ := by
    refine ⟨fun t => (hM.integrable t).congr (hEq.mono fun _ h => h t), ?_⟩
    intro s t hst A hA
    rw [← integral_congr_ae (ae_restrict_of_ae (hEq.mono fun _ h => h t)),
      ← integral_congr_ae (ae_restrict_of_ae (hEq.mono fun _ h => h s))]
    exact (hM.setIntegral_eq hst hA).symm
  exact ⟨⟨hTransfer _ _ hM (ha.mono fun _ hp t => (hp t).1.1),
    hTransfer _ _ hN (ha.mono fun _ hp t => (hp t).1.2)⟩,
    ha.mono fun _ hp t => (hp t).2⟩

end ISDE
