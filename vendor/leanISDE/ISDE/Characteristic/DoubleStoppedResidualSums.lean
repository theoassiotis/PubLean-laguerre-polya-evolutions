import ISDE.Characteristic.ResidualTraceEnergy

/-! A second stop at a fixed trace level bounds the energy of each
initially localized finite sum independently of its amplitude cutoff. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- A finite sum of the local residuals in (132). -/
noncomputable def finiteResidualSum (η : ℝ) (J : Finset ℕ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  ∑ i ∈ J, enhancedParticleResidual η i t p

theorem stronglyAdapted_finiteResidualSum (η : ℝ) (J : Finset ℕ) :
    StronglyAdapted pathFiltration (finiteResidualSum η J) := by
  intro t
  exact (Finset.measurable_sum J (fun i _ =>
    (stronglyAdapted_enhancedParticleResidual η i t).measurable)).stronglyMeasurable

theorem continuous_finiteResidualSum (η : ℝ) (J : Finset ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) : Continuous (fun t => finiteResidualSum η J t p) :=
  continuous_finsetSum J fun i _ => continuous_enhancedParticleResidual_along_strict η i p hp

private theorem martingale_finite_sum {ι : Type*}
    {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (J : Finset ι) (M : ι → Time → Path OmegaPlus → ℝ)
    (hM : ∀ i ∈ J, Martingale (M i) pathFiltration μ) :
    Martingale (fun t p => ∑ i ∈ J, M i t p) pathFiltration μ := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [sum_empty] using martingale_const pathFiltration μ (0 : ℝ)
  | insert i J hi ih =>
    have h := (hM i (mem_insert_self _ _)).add (ih fun j hj => hM j (mem_insert_of_mem hj))
    change Martingale (fun t p => M i t p + ∑ j ∈ J, M j t p) pathFiltration μ at h
    simpa only [sum_insert hi] using h

/-- The product and sum identities at two successive exits give a
martingale whose second moment is bounded by the trace-controlled energy. -/
theorem exists_doubleStoppedResidualSum {η : ℝ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) (K : ℕ)
    (J : Finset ℕ) (hJ : J ⊆ range K) (k : ℕ) (hk : ∀ i ∈ J, k ≤ i)
    (L R : ℝ) (C T : Time)
    (hL₀ : ∀ᵐ p ∂μ, (gamma (p 0) : ℝ) ≤ L)
    (hR₀ : ∀ᵐ p ∂μ, (gamma (p 0) : ℝ) ≤ R)
    (hM : ∀ i < K, Martingale (Finite.closedExitStopped
      (residualTraceSensor K (enhancedParticleResidual η) L) C (enhancedParticleResidual η i))
      pathFiltration μ)
    (hV : ∀ i j, i < K → j < K → Martingale (Finite.closedExitStopped
      (residualTraceSensor K (enhancedParticleResidual η) L) C
      (compensatedResidualProduct (enhancedParticleResidual η) i j)) pathFiltration μ) :
    let σ := boundedClosedExitTime (traceExitSensor R) T
    let τ := boundedClosedExitTime (residualTraceSensor K (enhancedParticleResidual η) L) C
    ∃ M : Time → Path OmegaPlus → ℝ, Martingale M pathFiltration μ ∧
      (∀ᵐ p ∂μ, ∀ t, M t p = finiteResidualSum η J (min (min t (σ p)) (τ p)) p) ∧
      ∀ t, Integrable (fun p => M t p ^ 2) μ ∧
        (∫ p, M t p ^ 2 ∂μ) ≤ (T:ℝ) * (R^2 / ((k:ℝ)+1)) := by
  let Y := enhancedParticleResidual η
  let q := residualTraceSensor K Y L
  let τ := boundedClosedExitTime q C
  let σ := boundedClosedExitTime (traceExitSensor R) T
  let M₀ (t : Time) (p : Path OmegaPlus) :=
    ∑ i ∈ J, Finite.closedExitStopped q C (Y i) t p
  let V₀ (t : Time) (p : Path OmegaPlus) :=
    ∑ i ∈ J, ∑ j ∈ J, Finite.closedExitStopped q C (compensatedResidualProduct Y i j) t p
  have hM₀ : Martingale M₀ pathFiltration μ :=
    martingale_finite_sum J _ (fun i hi => hM i (mem_range.mp (hJ hi)))
  have hV₀ : Martingale V₀ pathFiltration μ :=
    martingale_finite_sum J _ (fun i hi => martingale_finite_sum J _ (fun j hj =>
      hV i j (mem_range.mp (hJ hi)) (mem_range.mp (hJ hj))))
  have hYc : ∀ᵐ p ∂μ, ∀ i, Continuous (fun t => Y i t p) :=
    hStrict.mono fun p hp i => continuous_enhancedParticleResidual_along_strict η i p hp
  have hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    hYc.mono fun p hp => continuous_residualTraceSensor K Y p (fun i _ => hp i) L
  have hM₀' : ∀ᵐ p ∂μ, ∀ t, M₀ t p = finiteResidualSum η J (min t (τ p)) p := by
    have h := ae_all_iff.mpr (fun i => Finite.ae_closedExitStopped_eq q C hqc (Y i)
      (hYc.mono fun _ hp => hp i))
    filter_upwards [h] with p hp t
    unfold M₀ finiteResidualSum
    exact Finset.sum_congr rfl fun i _ => hp i t
  have hV₀' : ∀ᵐ p ∂μ, ∀ t, V₀ t p =
      (finiteResidualSum η J (min t (τ p)) p)^2 - residualEnergy J (min t (τ p)) p := by
    have h := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => Finite.ae_closedExitStopped_eq q C hqc
      (compensatedResidualProduct Y i j) (hYc.mono fun p hp =>
        continuous_compensatedResidualProduct Y i j p (hp i) (hp j))))
    filter_upwards [h] with p hp t
    calc
      V₀ t p = ∑ i ∈ J, ∑ j ∈ J, compensatedResidualProduct Y i j (min t (τ p)) p :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hp i j t
      _ = _ := sum_compensatedResidualProduct J Y _ p
  have hM₀c : ∀ᵐ p ∂μ, Continuous (fun t => M₀ t p) := by
    filter_upwards [hStrict,hM₀'] with p hp he
    simp only [he]
    exact (continuous_finiteResidualSum η J p hp).comp (continuous_id.min continuous_const)
  have hV₀c : ∀ᵐ p ∂μ, Continuous (fun t => V₀ t p) := by
    filter_upwards [hStrict,hV₀'] with p hp he
    simp only [he]
    exact (((continuous_finiteResidualSum η J p hp).pow 2).sub
      (continuous_finsetSum J fun i _ => continuous_enhancedParticleBracket_in_time i i p)).comp
        (continuous_id.min continuous_const)
  let B := (J.card : ℝ) * L
  have hBefore : ∀ᵐ p ∂μ, ∀ t ≤ τ p,
      ‖finiteResidualSum η J t p‖ ≤ B ∧ (gamma (p t) : ℝ) ≤ L := by
    filter_upwards [hYc,hL₀] with p hp h0 t ht
    have h := residualTraceSize_bounds K Y p (fun i _ => hp i)
      (fun i _ => enhancedParticleResidual_zero η i p) h0 C t ht
    refine ⟨(norm_sum_le _ _).trans ?_, h.2⟩
    exact (Finset.sum_le_card_nsmul _ _ L
      (fun i hi => h.1 i (mem_range.mp (hJ hi)))).trans_eq (nsmul_eq_mul _ _)
  have hMB : ∀ᵐ p ∂μ, ∀ t, ‖M₀ t p‖ ≤ B := by
    filter_upwards [hBefore,hM₀'] with p hb he t
    rw [he t]
    exact (hb _ (min_le_right _ _)).1
  let D := (J.card : ℝ) * (L^2 * (C:ℝ))
  have hVB : ∀ᵐ p ∂μ, ∀ t, ‖V₀ t p‖ ≤ B^2+D := by
    filter_upwards [hBefore,hV₀'] with p hb he t
    let u := min t (τ p)
    have hu : u ≤ τ p := min_le_right _ _
    have huC : u ≤ C := hu.trans (boundedClosedExitTime_le _ _ _)
    have hS := (hb u hu).1
    have hE : ‖residualEnergy J u p‖ ≤ D := by
      apply (norm_sum_le _ _).trans
      refine (Finset.sum_le_card_nsmul _ _ (L^2 * (C:ℝ)) (fun i _ => ?_)).trans_eq
        (nsmul_eq_mul _ _)
      exact (norm_enhancedParticleBracket_le_of_trace_bound i i p u
        (fun v hv => (hb v (hv.trans hu)).2)).trans
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr huC) (sq_nonneg L))
    rw [he t]
    apply (norm_sub_le _ _).trans
    exact add_le_add (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hS _) hE
  let M := Finite.closedExitStopped (traceExitSensor R) T M₀
  let V := Finite.closedExitStopped (traceExitSensor R) T V₀
  have hTracec : ∀ᵐ p ∂μ, Continuous (fun t => traceExitSensor R t p) :=
    Eventually.of_forall (continuous_traceExitSensor R)
  have hMm : Martingale M pathFiltration μ :=
    Finite.martingale_closedExitStopped pathFiltration (traceExitSensor R)
      (stronglyAdapted_traceExitSensor R) hTracec T M₀ hM₀ hM₀c B hMB
  have hVm : Martingale V pathFiltration μ :=
    Finite.martingale_closedExitStopped pathFiltration (traceExitSensor R)
      (stronglyAdapted_traceExitSensor R) hTracec T V₀ hV₀ hV₀c (B^2+D) hVB
  have hM' : ∀ᵐ p ∂μ, ∀ t,
      M t p = finiteResidualSum η J (min (min t (σ p)) (τ p)) p := by
    filter_upwards [Finite.ae_closedExitStopped_eq (traceExitSensor R) T hTracec M₀ hM₀c,hM₀'] with
      p hm h₀ t
    exact (hm t).trans (h₀ (min t (σ p)))
  have hV' : ∀ᵐ p ∂μ, ∀ t,
      V t p = (M t p)^2 - residualEnergy J (min (min t (σ p)) (τ p)) p := by
    filter_upwards [Finite.ae_closedExitStopped_eq (traceExitSensor R) T hTracec V₀ hV₀c,hV₀',hM'] with
      p hv h₀ hm t
    rw [hm t]
    exact (hv t).trans (h₀ (min t (σ p)))
  have hE₀ : ∀ᵐ p ∂μ, V 0 p = 0 := by
    filter_upwards [hM',hV'] with p hm hv
    simp [hv 0, hm 0, finiteResidualSum, residualEnergy]
  have hIntegralV (t : Time) : (∫ p, V t p ∂μ) = 0 := by
    have he := hVm.setIntegral_eq (bot_le (a := t)) (MeasurableSet.univ (m := pathFiltration 0))
    simp only [setIntegral_univ] at he
    exact he.symm.trans ((integral_congr_ae hE₀).trans (integral_zero _ _))
  refine ⟨M,hMm,hM',fun t => ?_⟩
  have hI : Integrable (fun p => M t p ^ 2) μ := by
    apply (integrable_const (B^2)).mono' ((hMm.integrable t).aestronglyMeasurable.pow 2)
    filter_upwards [hM',hBefore] with p hm hb
    change ‖M t p ^ 2‖ ≤ B ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), hm t]
    let u := min (min t (σ p)) (τ p)
    have hu : u ≤ τ p := min_le_right _ _
    have hbound := (hb u hu).1
    rw [← sq_abs (finiteResidualSum η J u p)]
    exact pow_le_pow_left₀ (abs_nonneg _) hbound _
  refine ⟨hI,?_⟩
  let E := (T:ℝ) * (R^2 / ((k:ℝ)+1))
  calc
    _ ≤ ∫ p, V t p + E ∂μ := by
      apply integral_mono_ae hI ((hVm.integrable t).add (integrable_const E))
      filter_upwards [hV',hR₀] with p hv h0
      let u := min (min t (σ p)) (τ p)
      have hσ : u ≤ σ p := (min_le_left _ _).trans (min_le_right _ _)
      have huT : u ≤ T := hσ.trans (boundedClosedExitTime_le _ _ _)
      have hE := residualEnergy_le_of_trace_bound J k hk p u
        (fun v hv => trace_le_before_raw_traceExit R T p h0 v (hv.trans hσ))
      have hET : residualEnergy J u p ≤ E :=
        hE.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr huT) (by positivity))
      change M t p ^ 2 ≤ V t p + E
      rw [hv t]
      linarith only [hET]
    _ = E := by rw [integral_add (hVm.integrable t) (integrable_const E),
      hIntegralV, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, zero_add]

end ISDE
