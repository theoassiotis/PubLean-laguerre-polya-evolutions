module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupationAnalytic
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import LaguerreEvolution.Internal.ClosedExitClockControl
public import LaguerreEvolution.Internal.UniformTimeWeightSum
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
import Mathlib.Tactic

/-! Measurability and deterministic integration for actual continuous trace
occupation integrals at a bounded stopping clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

lemma countable_clock_aestronglyMeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω}
    (Y : α → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (Y t) P)
    (τ : Ω → α) (hτ : Measurable τ) (hcount : (Set.range τ).Countable) :
    AEStronglyMeasurable (fun ω => Y (τ ω) ω) P := by
  let Z := fun t => (hm t).mk (Y t)
  have hZ := measurable_countable_clock_evaluation Z
    (fun t => (hm t).stronglyMeasurable_mk.measurable) τ hτ hcount
  let : Countable (Set.range τ) := hcount.to_subtype
  have he : ∀ᵐ ω ∂P, ∀ t : Set.range τ, Y t ω = Z t ω :=
    ae_all_iff.mpr (fun t => (hm t).ae_eq_mk)
  exact hZ.stronglyMeasurable.aestronglyMeasurable.congr
    (he.mono fun ω hω => (hω ⟨τ ω, Set.mem_range_self ω⟩).symm)

lemma continuous_process_stopped_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    AEStronglyMeasurable (fun ω => Y (ρ ω) ω) P := by
  have hgrid (k : ℕ) : AEStronglyMeasurable (fun ω => Y (upwardTimeGrid k (ρ ω)) ω) P := by
    have hτ := upwardTimeGrid_isStoppingTime ℱ ρ hρ k
    have hcount : (Set.range (fun ω => (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0))).Countable := by
      apply (Set.countable_range (fun j : ℕ => (((j : ℝ≥0) / ((k : ℝ≥0) + 1)) : WithTop ℝ≥0))).mono
      rintro q ⟨ω, rfl⟩
      exact ⟨Nat.ceil (((k : ℝ≥0) + 1) * ρ ω), rfl⟩
    have hh := countable_clock_aestronglyMeasurable (fun (q : WithTop ℝ≥0) ω => Y q.untopA ω)
      (fun q => hm _) (fun ω => (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0)) hτ.measurable' hcount
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hh
  apply aestronglyMeasurable_of_tendsto_ae atTop hgrid
  exact hc.mono fun ω hω => (hω.tendsto _).comp (upwardTimeGrid_tendsto (ρ ω))

lemma timeIntegral_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℝ≥0 → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), Y r.toNNReal ω) P := by
  have hSm (n : ℕ) : AEStronglyMeasurable (uniformTimeWeightSum Y T n) P :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hm _).mul_const _)
  exact aestronglyMeasurable_of_tendsto_ae atTop hSm (uniformTimeWeightSum_tendsto_ae Y T hc)

lemma stopped_timeIntegral_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    AEStronglyMeasurable (fun ω => ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), Y r.toNNReal ω) P := by
  apply continuous_process_stopped_aestronglyMeasurable ℱ
    (fun T ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), Y r.toNNReal ω)
    (timeIntegral_aestronglyMeasurable Y hm hc) _ ρ hρ
  exact hc.mono fun ω hω => continuous_time_integral_of_path Y ω hω

lemma scaled_curvature_bound (ε z : ℝ) (hε : 0 < ε) :
    0 ≤ ε * softAbsoluteCurvature ε z ∧ ε * softAbsoluteCurvature ε z ≤ 1 := by
  refine ⟨mul_nonneg hε.le (softAbsoluteCurvature_nonneg ε z), ?_⟩
  have hh := mul_le_mul_of_nonneg_left (softAbsoluteCurvature_le ε z hε) hε.le
  simpa only [one_div, mul_inv_cancel₀ hε.ne'] using hh

lemma scaled_curvature_tendsto (z : ℝ) :
    Tendsto (fun n : ℕ => (1 / (n+1 : ℝ)) * softAbsoluteCurvature (1 / (n+1 : ℝ)) z)
      atTop (𝓝 (if z = 0 then 1 else 0)) := by
  have hε : ∀ n : ℕ, 0 < 1 / (n+1 : ℝ) := fun n => by positivity
  have hlim : Tendsto (fun n : ℕ => 1 / (n+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hz : z = 0
  · subst z
    simpa only [curvature_zero _ (hε _), mul_one_div_cancel (hε _).ne', ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · simp only [ite_eq_right hz]
    have hden : Real.sqrt (z^2 + 0^2) ^ 3 ≠ 0 := by positivity
    have hh := (hlim.mul (hlim.pow 2)).div
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hlim.pow 2)) |>.pow 3) hden
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at hh
    convert hh using 1
    funext n
    dsimp [softAbsoluteCurvature]
    ring

lemma continuous_curvature (ε : ℝ) (hε : 0 < ε) : Continuous (softAbsoluteCurvature ε) := by
  apply continuous_const.div
    ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).pow 3)
  intro z
  exact pow_ne_zero _ (softAbsolute_radius_pos ε z hε).ne'

/-- The actual smooth weighted occupation integral, at the actual clock. -/
def curvatureIntegral {Ω : Type*} (Z Q : ℝ≥0 → Ω → ℝ) (ρ : Ω → ℝ≥0)
    (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), softAbsoluteCurvature ε (Z r.toNNReal ω) * Q r.toNNReal ω

/-- The actual quadratic-variation weight spent on the zero trace. -/
def faceIntegral {Ω : Type*} (Z Q : ℝ≥0 → Ω → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), if Z r.toNNReal ω = 0 then Q r.toNNReal ω else 0

lemma scaled_curvatureIntegral_tendsto {Ω : Type*}
    (Z Q : ℝ≥0 → Ω → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω)
    (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (C : ℝ) (hb : ∀ t ≤ ρ ω, 0 ≤ Q t ω ∧ Q t ω ≤ C) :
    Tendsto (fun n : ℕ => (1 / (n+1 : ℝ)) * curvatureIntegral Z Q ρ (1 / (n+1 : ℝ)) ω)
      atTop (𝓝 (faceIntegral Z Q ρ ω)) := by
  have hε (n : ℕ) : 0 < 1 / (n+1 : ℝ) := by positivity
  let f := fun (n : ℕ) (r : ℝ) => ((1 / (n+1 : ℝ)) * softAbsoluteCurvature (1 / (n+1 : ℝ)) (Z r.toNNReal ω)) * Q r.toNNReal ω
  have hm (n : ℕ) : AEStronglyMeasurable (f n) (volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ))) := by
    apply Continuous.aestronglyMeasurable
    exact (continuous_const.mul ((continuous_curvature _ (hε n)).comp
      (hZ.comp continuous_real_toNNReal))).mul (hQ.comp continuous_real_toNNReal)
  have hb' (n : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), ‖f n r‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrρ : r.toNNReal ≤ ρ ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hq := hb r.toNNReal hrρ
    rw [show f n r = ((1 / (n+1 : ℝ)) * softAbsoluteCurvature (1 / (n+1 : ℝ)) (Z r.toNNReal ω)) * Q r.toNNReal ω from rfl,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scaled_curvature_bound _ _ (hε n)).1 hq.1)]
    exact (mul_le_of_le_one_left hq.1 (scaled_curvature_bound _ _ (hε n)).2).trans hq.2
  have hf : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)),
      Tendsto (fun n => f n r) atTop (𝓝 (if Z r.toNNReal ω = 0 then Q r.toNNReal ω else 0)) := by
    apply Eventually.of_forall
    intro r
    have hh := (scaled_curvature_tendsto (Z r.toNNReal ω)).mul_const (Q r.toNNReal ω)
    simpa only [ite_mul, one_mul, zero_mul] using hh
  have hi : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ))) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  have hh := tendsto_integral_of_dominated_convergence (fun _ : ℝ => C) hm hi hb' hf
  simpa only [f, faceIntegral, curvatureIntegral, integral_const_mul, mul_assoc] using hh

/-- An ε-independent genuine curvature estimate forces zero weighted face
occupation. This is the measure-theoretic edge of the semimartingale theorem. -/
lemma faceIntegral_ae_zero_of_curvature_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Z Q : ℝ≥0 → Ω → ℝ) (ρ : Ω → ℝ≥0)
    (hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQ : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 ≤ Q t ω ∧ Q t ω ≤ C)
    (M : ℝ)
    (hE : ∀ ε : ℝ, 0 < ε → Integrable (curvatureIntegral Z Q ρ ε) P ∧
      (∫ ω, curvatureIntegral Z Q ρ ε ω ∂P) ≤ M) :
    ∀ᵐ ω ∂P, faceIntegral Z Q ρ ω = 0 := by
  let ε := fun n : ℕ => 1 / (n+1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let F := fun n ω => ε n * curvatureIntegral Z Q ρ (ε n) ω
  have hFi (n : ℕ) : Integrable (F n) P := (hE _ (hε n)).1.const_mul _
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (faceIntegral Z Q ρ ω)) := by
    filter_upwards [hZ,hQ,hb] with ω hZω hQω hbω
    exact scaled_curvatureIntegral_tendsto Z Q ρ ω hZω hQω C hbω
  have hFb (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ C * T := by
    filter_upwards [hb] with ω hbω
    have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (ρ ω : ℝ)) measure_Ioc_lt_top (C := C) (f := fun r : ℝ =>
        ε n * softAbsoluteCurvature (ε n) (Z r.toNNReal ω) * Q r.toNNReal ω) (fun r hr => by
          have hq := hbω r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scaled_curvature_bound _ _ (hε n)).1 hq.1)]
          exact (mul_le_of_le_one_left hq.1 (scaled_curvature_bound _ _ (hε n)).2).trans hq.2)
    have he : F n ω = ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ),
        ε n * softAbsoluteCurvature (ε n) (Z r.toNNReal ω) * Q r.toNNReal ω := by
      simp only [F, curvatureIntegral, ← integral_const_mul, mul_assoc]
    rw [he]
    exact hh.trans (by
      rw [Real.volume_real_Ioc_of_le (ρ ω).coe_nonneg, sub_zero]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hT ω)) hC)
  have hFm : AEStronglyMeasurable (faceIntegral Z Q ρ) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hFi n).aestronglyMeasurable) hlim
  have hfaceb : ∀ᵐ ω ∂P, ‖faceIntegral Z Q ρ ω‖ ≤ C*T := by
    filter_upwards [hlim, ae_all_iff.mpr hFb] with ω hlimω hbω
    exact le_of_tendsto hlimω.norm (Eventually.of_forall hbω)
  have hfacei : Integrable (faceIntegral Z Q ρ) P := (integrable_const (C*T : ℝ)).mono' hFm hfaceb
  have heconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => C*T)
    (fun n => (hFi n).aestronglyMeasurable) (integrable_const _) hFb hlim
  have hn (n : ℕ) : 0 ≤ ∫ ω, F n ω ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [hb] with ω hbω
    apply mul_nonneg (hε n).le
    exact setIntegral_nonneg measurableSet_Ioc fun r hr =>
      mul_nonneg (softAbsoluteCurvature_nonneg _ _) (hbω _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1
  have he (n : ℕ) : (∫ ω, F n ω ∂P) ≤ ε n * M := by
    rw [show (∫ ω, F n ω ∂P) = ε n * ∫ ω, curvatureIntegral Z Q ρ (ε n) ω ∂P by change (∫ ω, ε n * curvatureIntegral Z Q ρ (ε n) ω ∂P) = _; rw [integral_const_mul]]
    exact mul_le_mul_of_nonneg_left (hE _ (hε n)).2 (hε n).le
  have hezero : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    apply squeeze_zero hn he
    simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const M
  have hfe : (∫ ω, faceIntegral Z Q ρ ω ∂P) = 0 := tendsto_nhds_unique heconv hezero
  apply (integral_eq_zero_iff_of_nonneg_ae _ hfacei).mp hfe
  filter_upwards [hb] with ω hbω
  apply setIntegral_nonneg measurableSet_Ioc
  intro r hr
  split_ifs
  · exact (hbω _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1
  · exact le_rfl

/-- Nondegeneracy on the actual zero face converts weighted occupation zero
into zero Lebesgue occupation; this is a pathwise statement only. -/
lemma ae_trace_ne_zero_of_faceIntegral_zero {Ω : Type*}
    (Z Q : ℝ≥0 → Ω → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω)
    (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (C : ℝ) (hb : ∀ t ≤ ρ ω, 0 ≤ Q t ω ∧ Q t ω ≤ C)
    (hface : faceIntegral Z Q ρ ω = 0)
    (hpos : ∀ t ≤ ρ ω, Z t ω = 0 → 0 < Q t ω) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), Z r.toNNReal ω ≠ 0 := by
  let f := fun r : ℝ => if Z r.toNNReal ω = 0 then Q r.toNNReal ω else 0
  have hm : Measurable f := by
    apply Measurable.ite
    · exact measurableSet_eq_fun (hZ.comp continuous_real_toNNReal).measurable measurable_const
    · exact (hQ.comp continuous_real_toNNReal).measurable
    · exact measurable_const
  have hfnonneg : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), 0 ≤ f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    dsimp [f]
    split_ifs
    · exact (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1
    · exact le_rfl
  have hfb : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), ‖f r‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hfnonneg] with r hr hn
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [f]
    split_ifs
    · exact (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)).2
    · exact le_trans (hb 0 bot_le).1 (hb 0 bot_le).2
  have hfi : Integrable f (volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ))) :=
    (integrableOn_const measure_Ioc_lt_top.ne).mono' hm.aestronglyMeasurable hfb
  have hzero : f =ᵐ[volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hfnonneg hfi).mp hface
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hzero] with r hr hz
  intro hzr
  have hq := hpos r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) hzr
  have : Q r.toNNReal ω = 0 := by simpa only [f, ite_eq_left hzr, Pi.zero_apply] using hz
  linarith

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
