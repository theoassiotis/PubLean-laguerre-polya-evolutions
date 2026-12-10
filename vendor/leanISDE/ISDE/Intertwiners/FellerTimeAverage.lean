import ISDE.Intertwiners.FellerNormContinuity
import ISDE.Intertwiners.StoppedPathMarkov
import Mathlib.Topology.UrysohnsLemma

/-! Averaged Feller observables and their estimates at bounded stopping
times. They give compact containment from semigroup approximation. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Interval NNReal Topology ZeroAtInfty ProbabilityTheory

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  {P : MarkovSemigroup E}

/-- The time average of a single Feller orbit, as an actual C₀ test. -/
noncomputable def fellerTimeAverage (F : IsFeller P) (L : Time) (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  ((L : ℝ)⁻¹) • (∫ r in (0 : ℝ)..(L : ℝ), F.operator r.toNNReal f)

private def c0EvalLinear (x : E) : C₀(E, ℝ) →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def c0EvalContinuousLinear (x : E) : C₀(E, ℝ) →L[ℝ] ℝ :=
  (c0EvalLinear x).mkContinuous 1 fun f => by
    change ‖f x‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact f.toBCF.norm_coe_le_norm x

theorem fellerTimeAverage_apply (F : IsFeller P) (L : Time) (f : C₀(E, ℝ)) (x : E) :
    fellerTimeAverage F L f x = (L : ℝ)⁻¹ *
      ∫ r in (0 : ℝ)..(L : ℝ), F.operator r.toNNReal f x := by
  have hI : IntervalIntegrable (fun r : ℝ => F.operator r.toNNReal f) volume 0 (L : ℝ) :=
    ((F.continuous_operator f).comp continuous_real_toNNReal).intervalIntegrable _ _
  change (L : ℝ)⁻¹ * (c0EvalContinuousLinear x) (∫ r in (0 : ℝ)..(L : ℝ), F.operator r.toNNReal f) = _
  rw [← (c0EvalContinuousLinear x).intervalIntegral_comp_comm hI]
  rfl

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
/-- Feller operators preserve the unit interval pointwise. -/
theorem IsFeller.operator_mem_unitInterval (F : IsFeller P) (t : Time) (f : C₀(E, ℝ))
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : E) :
    F.operator t f x ∈ Icc (0 : ℝ) 1 := by
  let _ := P.markov t
  rw [F.operator_apply]
  refine ⟨integral_nonneg fun x => (hf x).1, ?_⟩
  have h := integral_mono ((f.toBCF.integrable (P.kernel t x))) (integrable_const (1 : ℝ))
    (fun y => (hf y).2)
  simpa using h

theorem fellerTimeAverage_mem_unitInterval (F : IsFeller P) {L : Time} (hL : 0 < L)
    (f : C₀(E, ℝ)) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : E) :
    fellerTimeAverage F L f x ∈ Icc (0 : ℝ) 1 := by
  have hLp : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hc : Continuous (fun r : ℝ => F.operator r.toNNReal f x) :=
    (c0EvalContinuousLinear x).continuous.comp ((F.continuous_operator f).comp continuous_real_toNNReal)
  rw [fellerTimeAverage_apply]
  refine ⟨mul_nonneg (inv_nonneg.mpr hLp.le) (intervalIntegral.integral_nonneg_of_forall L.coe_nonneg
    (fun r => (F.operator_mem_unitInterval r.toNNReal f hf x).1)), ?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) L.coe_nonneg (hc.intervalIntegrable _ _)
    intervalIntegrable_const (fun r _ => (F.operator_mem_unitInterval r.toNNReal f hf x).2)
  have h := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hLp.le)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    inv_mul_cancel₀ hLp.ne'] using h

private theorem bounded_joint_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Time) (g : ℝ → Ω → ℝ)
    (hm : Measurable (Function.uncurry g)) (hb : ∀ r w, ‖g r w‖ ≤ 1) :
    Integrable (Function.uncurry g) ((volume.restrict (uIoc (0 : ℝ) (L : ℝ))).prod μ) := by
  let _ : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (L : ℝ))) :=
    isFiniteMeasure_restrict.mpr (by rw [uIoc_of_le L.coe_nonneg, Real.volume_Ioc]; finiteness)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => hb z.1 z.2)

set_option maxHeartbeats 600000 in
private theorem frozen_fellerTimeAverage_integral (F : IsFeller P) (L : Time) (f : C₀(E, ℝ))
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → E) (hX : Measurable X) :
    (∫ w, fellerTimeAverage F L f (X w) ∂μ) =
      (L : ℝ)⁻¹ * ∫ r in (0 : ℝ)..(L : ℝ), ∫ w, F.operator r.toNNReal f (X w) ∂μ := by
  let k (r : ℝ) (w : Ω) := F.operator r.toNNReal f (X w)
  have hk : Measurable (Function.uncurry k) := by
    have hv : Continuous (fun r : ℝ => (F.operator r.toNNReal f).toBCF) :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
        ((F.continuous_operator f).comp continuous_real_toNNReal)
    have hj : Continuous (fun z : ℝ × E => F.operator z.1.toNNReal f z.2) :=
      continuous_eval.comp ((hv.comp continuous_fst).prodMk continuous_snd)
    exact hj.measurable.comp (measurable_fst.prodMk (hX.comp measurable_snd))
  have hi := bounded_joint_integrable μ L k hk (fun r w => by
    simp only [k, Real.norm_of_nonneg (F.operator_mem_unitInterval r.toNNReal f hf (X w)).1]
    exact (F.operator_mem_unitInterval r.toNNReal f hf (X w)).2)
  simp_rw [fellerTimeAverage_apply, integral_const_mul]
  rw [intervalIntegral_integral_swap hi]

/-- Averaged bounded compact cutoffs can have mean as close to one as
desired under any initial probability, with no moment assumption. -/
theorem exists_fellerTimeAverage_integral_gt [SigmaCompactSpace E]
    (F : IsFeller P) {L : Time} (hL : 0 < L) (ν : ProbabilityMeasure E) {b : ℝ}
    (hb : b < 1) :
    ∃ f : C₀(E, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      b < ∫ x, fellerTimeAverage F L f x ∂ν.toMeasure := by
  classical
  have hCut (n : ℕ) : ∃ f : C₀(E, ℝ), EqOn f 1 (compactCovering E n) ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨g,hg,_,hK,hb⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_compactCovering E n) (t := (∅ : Set E)) isClosed_empty (disjoint_empty _)
    exact ⟨⟨g, hK.is_zero_at_infty⟩, hg, hb⟩
  choose f hOne hf using hCut
  have hF (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (1 : ℝ)) := by
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (X := E) x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hOne m (compactCovering_subset E hm hn)).symm
  have hP (r : ℝ) (x : E) : Tendsto (fun n => F.operator r.toNNReal (f n) x) atTop (𝓝 (1 : ℝ)) := by
    let _ := P.markov r.toNNReal
    simp_rw [F.operator_apply]
    have hh := tendsto_integral_filter_of_dominated_convergence
      (μ := P.kernel r.toNNReal x) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (Eventually.of_forall fun n => (f n).continuous.measurable.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x => by
        change ‖f n x‖ ≤ (1 : ℝ)
        rw [Real.norm_of_nonneg (hf n x).1]
        exact (hf n x).2)
      (integrable_const _)
      (Eventually.of_forall hF)
    simpa using hh
  have hA (x : E) : Tendsto (fun n => fellerTimeAverage F L (f n) x) atTop (𝓝 (1 : ℝ)) := by
    have hc (n : ℕ) : Continuous (fun r : ℝ => F.operator r.toNNReal (f n) x) :=
      (c0EvalContinuousLinear x).continuous.comp ((F.continuous_operator (f n)).comp continuous_real_toNNReal)
    have hh : Tendsto (fun n => ∫ r in (0 : ℝ)..(L : ℝ), F.operator r.toNNReal (f n) x)
        atTop (𝓝 (∫ _r in (0 : ℝ)..(L : ℝ), (1 : ℝ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      · exact Eventually.of_forall fun n => (hc n).aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
          have hb := F.operator_mem_unitInterval r.toNNReal (f n) (hf n) x
          rw [Real.norm_of_nonneg hb.1]
          exact hb.2
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun r _ => hP r x
    have hL' := NNReal.coe_pos.mpr hL
    simpa only [fellerTimeAverage_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one, inv_mul_cancel₀ hL'.ne'] using hh.const_mul (L : ℝ)⁻¹
  have hM : Tendsto (fun n => ∫ x, fellerTimeAverage F L (f n) x ∂ν.toMeasure) atTop (𝓝 (1 : ℝ)) := by
    have hh := tendsto_integral_filter_of_dominated_convergence
      (μ := ν.toMeasure) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (Eventually.of_forall fun n => (fellerTimeAverage F L (f n)).continuous.measurable.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x => by
        have hb := fellerTimeAverage_mem_unitInterval F hL (f n) (hf n) x
        change ‖fellerTimeAverage F L (f n) x‖ ≤ (1 : ℝ)
        rw [Real.norm_of_nonneg hb.1]
        exact hb.2)
      (integrable_const _)
      (Eventually.of_forall hA)
    simpa using hh
  obtain ⟨n, hn⟩ := (hM.eventually (Ioi_mem_nhds hb)).exists
  exact ⟨f n, hf n, hn⟩

variable [MetrizableSpace E] {μ : ProbabilityMeasure (Path E)}

/-- A bounded stopping clock can lower the expected average by at most
its horizon divided by the averaging time. This uses the exact strong Markov
law and the ordinary translated time integral along each continuous path. -/
theorem StrongMarkovLaw.integral_fellerTimeAverage_stopped_ge
    (h : StrongMarkovLaw P μ) (F : IsFeller P) {L : Time} (hL : 0 < L)
    (f : C₀(E, ℝ)) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (τ : Path E → Time) (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (T : Time) (hcap : ∀ p, τ p ≤ T) :
    (∫ p, fellerTimeAverage F L f (p 0) ∂μ.toMeasure) - (T : ℝ) / (L : ℝ) ≤
      ∫ p, fellerTimeAverage F L f (p (τ p)) ∂μ.toMeasure := by
  have hτm : Measurable τ := WithTop.measurable_untopA.comp hτ.measurable'
  have hfN (x : E) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  have hEval (σ : Path E → Time) (hσ : Measurable σ) : Measurable (fun p : Path E => p (σ p)) :=
    continuous_eval.measurable.comp (measurable_id.prodMk hσ)
  let M := μ.toMeasure
  let I (σ : Path E → Time) (p : Path E) : ℝ := ∫ r in (0 : ℝ)..(L : ℝ), f (p (σ p + r.toNNReal))
  have hMean (σ : Path E → Time) (hσ : IsStoppingTime pathFiltration
      (fun p => (σ p : WithTop Time))) :
      (∫ p, fellerTimeAverage F L f (p (σ p)) ∂M) = (L : ℝ)⁻¹ * ∫ p, I σ p ∂M := by
    have hσm : Measurable σ := WithTop.measurable_untopA.comp hσ.measurable'
    rw [frozen_fellerTimeAverage_integral F L f hf _ (hEval σ hσm)]
    have hStop (r : ℝ) : (∫ p, F.operator r.toNNReal f (p (σ p)) ∂M) =
        ∫ p, f (p (σ p + r.toNNReal)) ∂M := by
      simp only [F.operator_apply]
      have he := h _ hσ (Eventually.of_forall fun _ => WithTop.coe_ne_top)
        r.toNNReal univ MeasurableSet.univ f f.continuous.measurable hfN
      simpa only [Measure.restrict_univ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using he.symm
    simp_rw [hStop]
    let k (r : ℝ) (p : Path E) : ℝ := f (p (σ p + r.toNNReal))
    have hk : Measurable (Function.uncurry k) :=
      f.continuous.measurable.comp (continuous_eval.measurable.comp
        (measurable_snd.prodMk ((hσm.comp measurable_snd).add (measurable_real_toNNReal.comp measurable_fst))))
    have hi := bounded_joint_integrable M L k hk (fun r p => hfN _)
    rw [intervalIntegral_integral_swap hi]
  rw [hMean (fun _ => 0) (isStoppingTime_const pathFiltration (0 : Time)), hMean τ hτ]
  have hLower (p : Path E) : I (fun _ => 0) p - (T : ℝ) ≤ I τ p := by
    let H (r : ℝ) := f (p r.toNNReal)
    have hH : Continuous H := f.continuous.comp (p.continuous.comp continuous_real_toNNReal)
    let s : ℝ := τ p
    have hs : 0 ≤ s := (τ p).coe_nonneg
    have hc : s ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (hcap p)
    have hS : I τ p = ∫ r in s..s + (L : ℝ), H r := by
      have he : (∫ r in (0 : ℝ)..(L : ℝ), H (s + r)) = ∫ r in s..s + (L : ℝ), H r := by
        simpa only [zero_add, add_zero, add_comm s] using
          (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (L : ℝ)) H s)
      rw [← he]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le L.coe_nonneg] at hr
      change f (p (τ p + r.toNNReal)) = f (p ((s + r).toNNReal))
      rw [Real.toNNReal_add hs hr.1, Real.toNNReal_coe]
    have hA :
        (∫ r in s..s + (L : ℝ), H r) = (∫ r in (0 : ℝ)..(L : ℝ), H r) -
          (∫ r in (0 : ℝ)..s, H r) + ∫ r in (L : ℝ)..s + (L : ℝ), H r := by
      rw [intervalIntegral.integral_interval_sub_left (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
    have hLeft : (∫ r in (0 : ℝ)..s, H r) ≤ s := by
      simpa using intervalIntegral.integral_mono_on (μ := volume) hs (hH.intervalIntegrable _ _)
        (intervalIntegrable_const (c := (1 : ℝ))) (fun r _ => (hf (p r.toNNReal)).2)
    have hRight : 0 ≤ ∫ r in (L : ℝ)..s + (L : ℝ), H r :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) (fun r => (hf (p r.toNNReal)).1)
    rw [hS, hA]
    change (∫ r in (0 : ℝ)..(L : ℝ), f (p (0 + r.toNNReal))) - (T : ℝ) ≤ _
    simp only [zero_add]
    linarith only [hLeft, hRight, hc]
  have hLp : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hInt (σ : Path E → Time) (hσm : Measurable σ) : Integrable (I σ) M := by
    let k (r : ℝ) (p : Path E) : ℝ := f (p (σ p + r.toNNReal))
    have hk : Measurable (Function.uncurry k) :=
      f.continuous.measurable.comp (continuous_eval.measurable.comp
        (measurable_snd.prodMk ((hσm.comp measurable_snd).add (measurable_real_toNNReal.comp measurable_fst))))
    have hi := bounded_joint_integrable M L k hk (fun r p => hfN _)
    have hi' := hi.swap.integral_prod_left
    simpa only [I, k, Function.uncurry_def, Function.comp_def, Prod.swap, uIoc_of_le L.coe_nonneg,
      intervalIntegral.integral_of_le L.coe_nonneg] using hi'
  have hh := integral_mono_ae ((hInt _ measurable_const).sub (integrable_const (T : ℝ)))
    (hInt _ hτm) (Eventually.of_forall hLower)
  change (∫ p, I (fun _ => 0) p - (T : ℝ) ∂M) ≤ ∫ p, I τ p ∂M at hh
  rw [integral_sub (hInt _ measurable_const) (integrable_const (T : ℝ)),
    integral_const, probReal_univ, one_smul] at hh
  have hb := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hLp.le)
  convert hb using 1
  ring

end ISDE
