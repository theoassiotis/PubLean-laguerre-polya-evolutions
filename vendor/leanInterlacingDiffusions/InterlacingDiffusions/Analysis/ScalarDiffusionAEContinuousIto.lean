module

public import LaguerreEvolution.Internal.ContinuousItoVersion
public import LaguerreEvolution.Internal.ContinuousAdaptedDensity

/-! A genuine finite-horizon continuous Brownian integral for bounded adapted
integrands continuous at product-almost-every time/sample point. This allows
a possible path discontinuity at a random lifetime. Applying this bridge to
a killed lifetime cutoff requires its explicit product-AE continuity premise;
that application and endpoint convergence are not asserted in this module.
The predictable density proof extends the pinned left-step construction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem scalar_predictableStepFunction_tendsto_at {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (z : ℝ × Ω) (hcont : ContinuousAt (fun t => H t z.2) z.1.toNNReal) :
    Tendsto (fun n => predictableStepFunction H T n z) atTop (nhds (horizonIntegrand H T z)) := by
  by_cases hz : z.1 ∈ Ioc 0 (T : ℝ)
  · have hc (n) := uniformItoTime_cover T n hz
    choose k hk hzk using hc
    have hstart : Tendsto (fun n => (uniformItoTime T n (k n) : ℝ)) atTop (nhds z.1) := by
      have hwidth : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (nhds 0) := by
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop)
      have hdiff : Tendsto (fun n => (uniformItoTime T n (k n) : ℝ) - z.1) atTop (nhds 0) := by
        apply squeeze_zero_norm' ?_ hwidth
        filter_upwards with n
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hzk n).1.le), neg_sub]
        have h := (hzk n).2
        rw [uniformItoTime_next] at h
        linarith only [h]
      convert hdiff.add_const z.1 using 1 <;> simp only [sub_add_cancel, zero_add]
    have hnn : Tendsto (fun n => uniformItoTime T n (k n)) atTop (nhds z.1.toNNReal) := by
      have h := continuous_real_toNNReal.continuousAt.tendsto.comp hstart
      change Tendsto (fun n => Real.toNNReal (uniformItoTime T n (k n) : ℝ)) atTop
        (nhds z.1.toNNReal) at h
      simpa only [Real.toNNReal_coe] using h
    have hout := hcont.tendsto.comp hnn
    rw [horizonIntegrand, indicator_of_mem (show z ∈ itoTimeWindow T from hz)]
    exact hout.congr' (Filter.Eventually.of_forall fun n =>
      (predictableStepFunction_at_interval H T n (k n) (hk n) z (hzk n)).symm)
  · have heq : horizonIntegrand H T z = 0 :=
      indicator_of_notMem (show z ∉ itoTimeWindow T from hz) _
    rw [heq]
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n =>
      (predictableStepFunction_outside H T n z hz).symm)


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Product-AE point continuity suffices for the actual predictable left-step
approximations. No continuity at the random exceptional time is assumed. -/
theorem scalar_predictableStepFunction_tendsto_ae (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal) :
    ∀ᵐ z : ℝ × Ω ∂volume.prod P, Tendsto (fun n => predictableStepFunction K T n z) atTop
      (𝓝 (horizonIntegrand K T z)) :=
  hc.mono fun z hz => scalar_predictableStepFunction_tendsto_at K T z hz

/-- Construct the actual L² predictable-closure input by dominated convergence
of its literal adapted left-step approximations. -/
theorem scalar_aeContinuous_L2_approximation (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∃ hK : MemLp (horizonIntegrand K T) 2 (volume.prod P),
      Tendsto (fun n => intervalInputCombination ℱ P
        (predictableStepCombination ℱ K ha (boundedAdapted_memLp_two ℱ K ha C hb) T n))
        atTop (𝓝 (hK.toLp (horizonIntegrand K T))) := by
  let h2 := boundedAdapted_memLp_two ℱ K ha C hb
  let hs := predictableStepFunction_memLp_two ℱ K ha h2 T
  obtain ⟨hK, hconv⟩ := realL2_dominated_limit (predictableStepFunction K T)
    (horizonIntegrand K T) ((itoTimeWindow T).indicator (fun _ => (C : ℝ))) hs
    (horizonBound_memLp_two T C) (fun n => by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hb] with z hz
      exact (predictableStepFunction_bound K T C n z hz).trans (le_abs_self _))
    (scalar_predictableStepFunction_tendsto_ae K T hc)
  refine ⟨hK, hconv.congr' (Eventually.of_forall fun n => ?_)⟩
  apply Lp.ext
  exact (hs n).coeFn_toLp.trans (predictableStepCombination_coeFn ℱ K ha h2 T n).symm

/-- An actual predictable-closure input for the killed-lifetime use case.
The product-AE continuity premise remains explicit until that application. -/
def scalarAEContinuousInput (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) : predictableL2Closure ℱ P :=
  ⟨(scalar_aeContinuous_L2_approximation ℱ K ha hc C T hb).choose.toLp (horizonIntegrand K T), by
    obtain ⟨hK, hconv⟩ := scalar_aeContinuous_L2_approximation ℱ K ha hc C T hb
    exact (predictableL2Closure_isClosed ℱ P).mem_of_tendsto hconv
      (Eventually.of_forall fun n => Submodule.le_topologicalClosure _ ⟨_, rfl⟩)⟩

theorem scalarAEContinuousInput_coeFn (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ((scalarAEContinuousInput ℱ K ha hc C T hb).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand K T :=
  (scalar_aeContinuous_L2_approximation ℱ K ha hc C T hb).choose.coeFn_toLp

/-- Actual continuous true-L² martingale realization of the product-AE
continuous bounded integrand, valid through every time up to the fixed horizon.
This bridge constructs both the integral and its actual terminal classes. -/
theorem exists_scalar_aeContinuous_ito_on_horizon {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hc : ∀ᵐ z : ℝ × Ω ∂volume.prod P, ContinuousAt (fun t => K t z.2) z.1.toNNReal)
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K t ∧
          M t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  let H := scalarAEContinuousInput ℱ K ha hc C T hb
  obtain ⟨M, hMa, hMm, hMc, hM2, hMI⟩ := exists_continuous_ito_version hB ℱ hBa hind H
  refine ⟨M, hMa, hMm, hMc, hM2, ?_⟩
  intro t ht
  let G := scalarAEContinuousInput ℱ K ha hc C t hb
  have hG := scalarAEContinuousInput_coeFn ℱ K ha hc C t hb
  have htrunc : predictableL2Truncate ℱ P t H = G := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [predictableL2Truncate_coeFn ℱ P t H,
      scalarAEContinuousInput_coeFn ℱ K ha hc C T hb, hG] with z htr hHz hGz
    change (H.val : ℝ × Ω → ℝ) z = horizonIntegrand K T z at hHz
    rw [htr, hGz]
    by_cases hz : z ∈ itoTimeWindow t
    · have hzT : z ∈ itoTimeWindow T := ⟨hz.1, hz.2.trans ht⟩
      rw [indicator_of_mem hz, hHz]
      simp only [horizonIntegrand, indicator_of_mem hzT, indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, horizonIntegrand]
  refine ⟨G, hG, ?_⟩
  have h := hMI t
  change M t =ᵐ[P] ((itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind)
    (predictableL2Truncate ℱ P t H) : Ω → ℝ) at h
  rw [htrunc] at h
  exact h

end InterlacingDiffusions.Stochastic
