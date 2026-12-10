module

public import LaguerrePolyaEvolutions.ContinuousMartingaleL2Maximal
public import LaguerrePolyaEvolutions.BoundedItoShift
public import LaguerrePolyaEvolutions.BoundedItoEvents
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A generic original-filtration L² growth estimate for bounded real continuous processes.
No signed-state representation enters the hypotheses. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology
namespace LaguerrePolyaEvolutions
open GLNSpde GLNSpde.Draft

private lemma growth_prefix_nonneg (p : Path ℝ) (t : Time) : 0 ≤ prefixNorm t p := by
  unfold prefixNorm
  exact norm_nonneg _

private lemma growth_norm_le_prefix (p : Path ℝ) {t s : Time} (hs : s ≤ t) :
    ‖p s‖ ≤ prefixNorm t p :=
  le_of_not_gt fun h => (lt_irrefl _) ((prefixNorm_lt_iff.mp h) s hs)

private lemma growth_prefix_le (p : Path ℝ) (t : Time) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ≤ t, ‖p s‖ ≤ C) : prefixNorm t p ≤ C := by
  let : CompactSpace (Icc (0 : Time) t) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (ContinuousMap.norm_le _ hC).mpr fun s => h s.1 s.2.2

/-- Continuity of a continuous real path's compact-prefix norm in its horizon. -/
theorem growth_continuous_prefixNorm_horizon (p : Path ℝ) : Continuous (fun t : Time => prefixNorm t p) := by
  let I := Icc (0 : Time) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let U (t : Time) : C(I, ℝ) :=
    ⟨fun s => p (t * s.1), p.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hU : Continuous U := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact p.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have heq (t : Time) : prefixNorm t p = ‖U t‖ := by
    apply le_antisymm
    · apply growth_prefix_le p t (norm_nonneg _)
      intro s hs
      by_cases ht : t = 0
      · have hs0 : s = 0 := le_antisymm (ht ▸ hs) bot_le
        simpa only [U, ContinuousMap.coe_mk, mul_zero, hs0] using
          (U t).norm_coe_le_norm (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I)
      · have ht' : 0 < t := pos_iff_ne_zero.mpr ht
        let q : I := ⟨s / t, ⟨bot_le, (div_le_one ht').mpr hs⟩⟩
        have hq : t * q.1 = s := by simp only [q, mul_comm t, div_mul_cancel₀ _ ht]
        simpa only [U, ContinuousMap.coe_mk, hq] using (U t).norm_coe_le_norm q
    · apply (ContinuousMap.norm_le _ (growth_prefix_nonneg p t)).mpr
      intro s
      exact growth_norm_le_prefix p (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left s.2.2 (show (0 : Time) ≤ t from bot_le))
  simpa only [heq] using hU.norm

/-- Generic Fubini for a bounded strongly measurable real time density. -/
theorem growth_timeIntegral_integral_swap {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Time → Ω → ℝ)
    (hf : StronglyMeasurable (uncurry f)) {B : ℝ} (hB : ∀ t ω, ‖f t ω‖ ≤ B) (t : Time) :
    Integrable (fun ω => timeIntegral (fun r => f r ω) t) μ ∧
      (∫ ω, timeIntegral (fun r => f r ω) t ∂μ) = timeIntegral (fun r => ∫ ω, f r ω ∂μ) t := by
  let g (z : ℝ × Ω) := f z.1.toNNReal z.2
  have hg : StronglyMeasurable g := hf.comp_measurable
    ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable g ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod μ) :=
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall fun z => hB _ _)
  constructor
  · simpa only [timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg, g] using hi.integral_prod_right
  · have hi' : Integrable g ((volume.restrict (uIoc (0 : ℝ) (t : ℝ))).prod μ) := by
      simpa only [uIoc_of_le t.coe_nonneg] using hi
    exact (intervalIntegral_integral_swap (f := fun r ω => g (r, ω)) hi').symm

private theorem growth_timeIntegral_mono_nonneg {f : Time → ℝ} (hf : Continuous f)
    (h0 : ∀ q, 0 ≤ f q) {s t : Time} (hst : s ≤ t) :
    timeIntegral f s ≤ timeIntegral f t := by
  let g (r : ℝ) := f r.toNNReal
  have hg : Continuous g := hf.comp continuous_real_toNNReal
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := g) (NNReal.coe_le_coe.mpr hst) (fun r _ => h0 r.toNNReal)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (s : ℝ)) (hg.intervalIntegrable (μ := volume) (s : ℝ) t)
  change (∫ r in (0 : ℝ)..(s : ℝ), g r) ≤ ∫ r in (0 : ℝ)..(t : ℝ), g r
  linarith

private theorem growth_sq_integral_le {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ r, 0 ≤ f r) (t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), f r)^2 ≤ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), (f r)^2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have hmf : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      (((hf.pow 2).intervalIntegrable (0 : ℝ) (t : ℝ)).1)
  have hmc : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall h0) (Eventually.of_forall fun _ => zero_le_one) hmf hmc
  have hvol : μ.real univ = (t : ℝ) := by
    simp [μ, measureReal_def, Real.volume_Ioc]
  simp only [mul_one, one_pow, Real.rpow_two, integral_const, smul_eq_mul,
    ← Real.sqrt_eq_rpow, hvol] at h
  have hsq := pow_le_pow_left₀ (integral_nonneg h0 : 0 ≤ ∫ r, f r ∂μ) h 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun r => sq_nonneg (f r)),
    Real.sq_sqrt t.coe_nonneg, mul_comm] at hsq
  simpa only [intervalIntegral.integral_of_le t.coe_nonneg, μ] using hsq

/-- Continuous primitive path of a bounded progressive real density. -/
def growthPrimitivePath {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration Time m}
    {b : Process Ω ℝ} (hb : IsStronglyProgressive F b) {B : ℝ}
    (hB : ∀ t ω, ‖b t ω‖ ≤ B) (ω : Ω) : Path ℝ :=
  ⟨fun t => primitive b t ω, (intervalIntegral.continuous_primitive
    (fun s t => intervalIntegrable_progressive_density hb hB ω s t) 0).comp NNReal.continuous_coe⟩

/-- Deterministic drift-prefix energy controlled by the evolving state-prefix energy. -/
theorem growth_drift_prefix_energy {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {b : Process Ω ℝ} (hb : IsStronglyProgressive F b)
    {B : ℝ} (hB : ∀ t ω, ‖b t ω‖ ≤ B) (Y : Ω → Path ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ t ω, ‖b t ω‖ ≤ C * ‖Y ω t‖) (ω : Ω) (t : Time) :
    prefixNorm t (growthPrimitivePath hb hB ω) ^ 2 ≤
      (t : ℝ) * C ^ 2 * timeIntegral (fun r => prefixNorm r (Y ω) ^ 2) t := by
  let e (r : Time) := prefixNorm r (Y ω)
  have he : Continuous e := growth_continuous_prefixNorm_horizon _
  have he₀ (r : Time) : 0 ≤ e r := growth_prefix_nonneg _ _
  have hI₀ : 0 ≤ timeIntegral e t := intervalIntegral.integral_nonneg t.coe_nonneg (fun r _ => he₀ r.toNNReal)
  have hsup : prefixNorm t (growthPrimitivePath hb hB ω) ≤ C * timeIntegral e t := by
    apply growth_prefix_le _ t (mul_nonneg hC hI₀)
    intro s hs
    have hib := intervalIntegrable_progressive_density hb hB ω 0 (s : ℝ)
    have hibnorm : IntervalIntegrable (fun r : ℝ => ‖b r.toNNReal ω‖) volume 0 (s : ℝ) := hib.norm
    have hge := ((he.comp continuous_real_toNNReal).const_mul C).intervalIntegrable (μ := volume) 0 (s : ℝ)
    change ‖∫ r in (0 : ℝ)..(s : ℝ), b r.toNNReal ω‖ ≤ _
    calc
      _ ≤ ∫ r in (0 : ℝ)..(s : ℝ), ‖b r.toNNReal ω‖ := intervalIntegral.norm_integral_le_integral_norm s.coe_nonneg
      _ ≤ ∫ r in (0 : ℝ)..(s : ℝ), C * e r.toNNReal := by
        apply intervalIntegral.integral_mono_on s.coe_nonneg hibnorm hge
        intro r _
        exact (hgrowth _ ω).trans (mul_le_mul_of_nonneg_left (growth_norm_le_prefix (Y ω) le_rfl) hC)
      _ = C * timeIntegral e s := by rw [timeIntegral, intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (growth_timeIntegral_mono_nonneg he he₀ hs) hC
  have hcs := growth_sq_integral_le (he.comp continuous_real_toNNReal) (fun r => he₀ r.toNNReal) t
  change (timeIntegral e t)^2 ≤ (t : ℝ) * timeIntegral (fun r => e r ^ 2) t at hcs
  calc
    _ ≤ (C * timeIntegral e t)^2 := pow_le_pow_left₀ (growth_prefix_nonneg _ _) hsup 2
    _ = C^2 * (timeIntegral e t)^2 := mul_pow _ _ _
    _ ≤ C^2 * ((t : ℝ) * timeIntegral (fun r => e r ^ 2) t) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by ring

private lemma growth_prefix_sq_bound {Ω : Type} (Y : Ω → Path ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hY : ∀ ω t, ‖Y ω t‖ ≤ U) (ω : Ω) (t : Time) : ‖prefixNorm t (Y ω) ^ 2‖ ≤ U ^ 2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (growth_prefix_nonneg _ _) (growth_prefix_le _ t hU (fun s _ => hY ω s)) 2

private lemma growth_prefix_sq_integrable {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → Path ℝ) (hYm : Measurable Y)
    {U : ℝ} (hU : 0 ≤ U) (hY : ∀ ω t, ‖Y ω t‖ ≤ U) (t : Time) :
    Integrable (fun ω => prefixNorm t (Y ω) ^ 2) μ :=
  Integrable.of_bound (((continuous_prefixNorm t).measurable.comp hYm).pow_const 2).aestronglyMeasurable
    (U ^ 2) (Eventually.of_forall fun ω => growth_prefix_sq_bound Y hU hY ω t)

/-- The evolving second moment of the continuous-path prefix norm. -/
def growthMoment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Path ℝ) (t : Time) : ℝ :=
  ∫ ω, prefixNorm t (Y ω) ^ 2 ∂μ

private lemma growth_moment_continuous {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → Path ℝ) (hYm : Measurable Y)
    {U : ℝ} (hU : 0 ≤ U) (hY : ∀ ω t, ‖Y ω t‖ ≤ U) :
    Continuous (fun t : ℝ => growthMoment μ Y t.toNNReal) := by
  apply continuous_of_dominated (bound := fun _ => U ^ 2)
  · intro t
    exact (((continuous_prefixNorm t.toNNReal).measurable.comp hYm).pow_const 2).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun ω => growth_prefix_sq_bound Y hU hY ω t.toNNReal
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => ((growth_continuous_prefixNorm_horizon (Y ω)).pow 2).comp continuous_real_toNNReal

private lemma growth_prefix_swap {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → Path ℝ) (hYm : Measurable Y)
    {U : ℝ} (hU : 0 ≤ U) (hY : ∀ ω t, ‖Y ω t‖ ≤ U) (t : Time) :
    Integrable (fun ω => timeIntegral (fun r => prefixNorm r (Y ω) ^ 2) t) μ ∧
      (∫ ω, timeIntegral (fun r => prefixNorm r (Y ω) ^ 2) t ∂μ) = timeIntegral (growthMoment μ Y) t := by
  have hj : StronglyMeasurable (uncurry (fun r ω => prefixNorm r (Y ω) ^ 2)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => (growth_continuous_prefixNorm_horizon _).pow 2)
      (fun r => (((continuous_prefixNorm r).measurable.comp hYm).pow_const 2).stronglyMeasurable)
  exact growth_timeIntegral_integral_swap μ _ hj (fun r ω => growth_prefix_sq_bound Y hU hY ω r) t

private lemma growth_three_term_square (p q r : Path ℝ) (c : ℝ) (T : Time)
    (he : ∀ t, p t = c + q t + r t) :
    prefixNorm T p ^ 2 ≤ 3 * (c ^ 2 + prefixNorm T q ^ 2 + prefixNorm T r ^ 2) := by
  have hp : prefixNorm T p ≤ |c| + prefixNorm T q + prefixNorm T r := by
    apply growth_prefix_le p T (by positivity [growth_prefix_nonneg q T, growth_prefix_nonneg r T])
    intro t ht
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl (growth_norm_le_prefix q ht)))
      (growth_norm_le_prefix r ht))
  have hs := (sq_le_sq₀ (growth_prefix_nonneg p T) (by positivity [growth_prefix_nonneg q T, growth_prefix_nonneg r T])).mpr hp
  nlinarith [sq_nonneg (|c| - prefixNorm T q), sq_nonneg (|c| - prefixNorm T r),
    sq_nonneg (prefixNorm T q - prefixNorm T r), sq_abs c]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Generic finite-measure bounded-state L² growth estimate from the original martingale
and its exact square compensator. The density may have stopping-time jumps. -/
theorem boundedGrowth_L2_bound {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration Time m)
    (Y N : Ω → Path ℝ) (hYm : Measurable Y)
    (hN : Martingale (fun t ω => N ω t) F μ) (hN0 : ∀ ω, N ω 0 = 0)
    (b q : Process Ω ℝ) (hb : IsStronglyProgressive F b) (hq : IsStronglyProgressive F q)
    (hSq : Martingale (fun t ω => (N ω t) ^ 2 - primitive q t ω) F μ)
    {U V C D Q : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hYU : ∀ ω t, ‖Y ω t‖ ≤ U) (hNV : ∀ ω t, ‖N ω t‖ ≤ V)
    (hbC : ∀ t ω, ‖b t ω‖ ≤ C * ‖Y ω t‖) (hqQ : ∀ t ω, ‖q t ω‖ ≤ Q)
    (hqD : ∀ t ω, q t ω ≤ D * (Y ω t) ^ 2)
    (hsplit : ∀ t ω, Y ω t = Y ω 0 + N ω t + primitive b t ω) (T : Time) :
    growthMoment μ Y T ≤ 3 * Real.exp ((12 * D + 3 * (T : ℝ) * C ^ 2) * (T : ℝ)) *
      ∫ ω, (Y ω 0) ^ 2 ∂μ := by
  have hbB : ∀ t ω, ‖b t ω‖ ≤ C * U := fun t ω => (hbC t ω).trans (mul_le_mul_of_nonneg_left (hYU ω t) hC)
  let A := growthPrimitivePath hb hbB
  have hAm : Measurable A := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((stronglyAdapted_timeIntegral_of_progressive hb t).mono (F.le t)).measurable
  have hi0 : Integrable (fun ω => (Y ω 0) ^ 2) μ :=
    Integrable.of_bound (((ContinuousMap.measurable_eval 0).comp hYm).pow_const 2).aestronglyMeasurable
      (U ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hYU ω 0) 2)
  have hvol (t : Time) (ht : t ≤ T) : growthMoment μ Y t ≤
      3 * (∫ ω, (Y ω 0) ^ 2 ∂μ) + (12 * D + 3 * (T : ℝ) * C ^ 2) * timeIntegral (growthMoment μ Y) t := by
    obtain ⟨hJi, hJ⟩ := growth_prefix_swap μ Y hYm hU hYU t
    have hJ0 : 0 ≤ timeIntegral (growthMoment μ Y) t := by
      apply intervalIntegral.integral_nonneg t.coe_nonneg
      intro r _
      exact integral_nonneg fun ω => sq_nonneg _
    have hAi : Integrable (fun ω => prefixNorm t (A ω) ^ 2) μ :=
      (hJi.const_mul ((t : ℝ) * C ^ 2)).mono'
        (((continuous_prefixNorm t).measurable.comp hAm).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact growth_drift_prefix_energy hb hbB Y hC hbC ω t)
    have hAE := integral_mono hAi (hJi.const_mul ((t : ℝ) * C ^ 2))
      (fun ω => growth_drift_prefix_energy hb hbB Y hC hbC ω t)
    rw [integral_const_mul, hJ] at hAE
    have hNi := bounded_continuous_martingale_sup_square_integrable μ F N hN t V hV (fun ω s _ => hNV ω s)
    have hDoob := bounded_continuous_martingale_L2_maximal μ F N hN t V hV (fun ω s _ => hNV ω s)
    have hNt : Integrable (fun ω => (N ω t) ^ 2) μ := Integrable.of_bound
      (((hN.stronglyAdapted t).mono (F.le t)).pow 2).aestronglyMeasurable (V ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hNV ω t) 2)
    have hqt := integrable_primitive hq hqQ (P := μ) t
    have hNE : (∫ ω, (N ω t) ^ 2 ∂μ) = ∫ ω, primitive q t ω ∂μ := by
      have hh := hSq.setIntegral_eq (show (0 : Time) ≤ t from bot_le) (MeasurableSet.univ : MeasurableSet[F 0] univ)
      simp only [Measure.restrict_univ] at hh
      have hz : (∫ ω, (N ω 0) ^ 2 - primitive q 0 ω ∂μ) = 0 := by simp [hN0, primitive, timeIntegral]
      rw [hz, integral_sub hNt hqt] at hh
      linarith
    have hqpath (ω : Ω) : primitive q t ω ≤ D * timeIntegral (fun r => prefixNorm r (Y ω) ^ 2) t := by
      have hiq := intervalIntegrable_progressive_density hq hqQ ω 0 (t : ℝ)
      have hie : Continuous (fun r : ℝ => D * prefixNorm r.toNNReal (Y ω) ^ 2) := by
        simpa only [Function.comp_def, Pi.pow_apply] using
          (((growth_continuous_prefixNorm_horizon (Y ω)).pow 2).comp continuous_real_toNNReal).const_mul D
      change (∫ r in (0 : ℝ)..(t : ℝ), q r.toNNReal ω) ≤ D * ∫ r in (0 : ℝ)..(t : ℝ), prefixNorm r.toNNReal (Y ω) ^ 2
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on t.coe_nonneg hiq (hie.intervalIntegrable (μ := volume) _ _)
      intro r _
      refine (hqD _ ω).trans (mul_le_mul_of_nonneg_left ?_ hD)
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (growth_norm_le_prefix (Y ω) (s := r.toNNReal) le_rfl) 2
    have hQE := integral_mono hqt (hJi.const_mul D) hqpath
    rw [integral_const_mul, hJ, ← hNE] at hQE
    have hdecomp := integral_mono (growth_prefix_sq_integrable μ Y hYm hU hYU t)
      (((hi0.add hNi).add hAi).const_mul 3)
      (fun ω => growth_three_term_square (Y ω) (N ω) (A ω) (Y ω 0) t (fun s => hsplit s ω))
    simp only [Pi.add_apply] at hdecomp
    rw [integral_const_mul,
      integral_add (f := fun ω => (Y ω 0) ^ 2 + prefixNorm t (N ω) ^ 2)
        (g := fun ω => prefixNorm t (A ω) ^ 2) (hi0.add hNi) hAi,
      integral_add (f := fun ω => (Y ω 0) ^ 2) (g := fun ω => prefixNorm t (N ω) ^ 2) hi0 hNi] at hdecomp
    have hAE' : (∫ ω, prefixNorm t (A ω) ^ 2 ∂μ) ≤ (T : ℝ) * C ^ 2 * timeIntegral (growthMoment μ Y) t :=
      hAE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) (sq_nonneg _)) hJ0)
    change growthMoment μ Y t ≤ _ at hdecomp
    linarith
  have hu := growth_moment_continuous μ Y hYm hU hYU
  have hgrvol : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), growthMoment μ Y t.toNNReal ≤
      3 * (∫ ω, (Y ω 0) ^ 2 ∂μ) + (12 * D + 3 * (T : ℝ) * C ^ 2) *
        ∫ s in (0 : ℝ)..t, growthMoment μ Y s.toNNReal := by
    intro t ht
    simpa only [timeIntegral, Real.coe_toNNReal _ ht.1] using
      (hvol t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2))
  have hg := le_exp_of_le_const_add_integral hu
    (show 0 ≤ 3 * ∫ ω, (Y ω 0) ^ 2 ∂μ from mul_nonneg (by norm_num) (integral_nonneg fun ω => sq_nonneg _))
    (show 0 ≤ 12 * D + 3 * (T : ℝ) * C ^ 2 by positivity) T.coe_nonneg
    (fun t _ => integral_nonneg fun ω => sq_nonneg _)
    hgrvol
  simpa only [Real.toNNReal_coe, mul_assoc, mul_left_comm, mul_comm] using hg (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩

/-- The same growth estimate retains every original initial event without normalizing its mass. -/
theorem boundedGrowth_L2_initial_event_bound {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration Time m)
    (Y N : Ω → Path ℝ) (hYm : Measurable Y)
    (hN : Martingale (fun t ω => N ω t) F μ) (hN0 : ∀ ω, N ω 0 = 0)
    (b q : Process Ω ℝ) (hb : IsStronglyProgressive F b) (hq : IsStronglyProgressive F q)
    (hSq : Martingale (fun t ω => (N ω t) ^ 2 - primitive q t ω) F μ)
    {U V C D Q : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hYU : ∀ ω t, ‖Y ω t‖ ≤ U) (hNV : ∀ ω t, ‖N ω t‖ ≤ V)
    (hbC : ∀ t ω, ‖b t ω‖ ≤ C * ‖Y ω t‖) (hqQ : ∀ t ω, ‖q t ω‖ ≤ Q)
    (hqD : ∀ t ω, q t ω ≤ D * (Y ω t) ^ 2)
    (hsplit : ∀ t ω, Y ω t = Y ω 0 + N ω t + primitive b t ω)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) (T : Time) :
    (∫ ω in A, prefixNorm T (Y ω) ^ 2 ∂μ) ≤
      3 * Real.exp ((12 * D + 3 * (T : ℝ) * C ^ 2) * (T : ℝ)) * ∫ ω in A, (Y ω 0) ^ 2 ∂μ :=
  boundedGrowth_L2_bound (μ.restrict A) F Y N hYm (martingale_restrict_initial_event hN hA) hN0
    b q hb hq (martingale_restrict_initial_event hSq hA) hU hV hC hD hYU hNV hbC hqQ hqD hsplit T

end LaguerrePolyaEvolutions
