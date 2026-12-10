module

public import GLNSpde.Finite.ClosedLogPath

/-! A weighted log drift controls the amount of time near a coincident
pair. This estimate uses only the coupled strict approximants. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology

namespace GLNSpde

open Draft

variable {n : ℕ}

def logGapRepulsion (u : ℝ) : ℝ := (Real.exp u - 1)⁻¹

private theorem logGapRepulsion_neg {u : ℝ} (hu : u ≠ 0) :
    logGapRepulsion (-u) = -1 - logGapRepulsion u := by
  have h := centeredLogInteraction_neg u
  simp only [centeredLogInteraction, ite_eq_right hu, ite_eq_right (neg_ne_zero.mpr hu)] at h
  unfold logGapRepulsion
  linarith

private theorem logGapRepulsion_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ logGapRepulsion u := by
  apply inv_nonneg.mpr
  apply sub_nonneg.mpr
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr hu

def logGapDriftOffset (n : ℕ) : ℝ := ∑ i : Fin n, ∑ j : Fin n,
  if i = j then 0 else min (i.val : ℝ) (j.val : ℝ)

/-- The rank-weighted log drift controls each positive-gap interaction.
Pairing `i,j` and `j,i` turns the signed inverse exponentials into
nonnegative terms after a fixed deterministic offset. -/
theorem logGapRepulsion_le_weightedDrift (θ : ℝ) (z : StrictY n) {a b : Fin n}
    (hab : a < b) :
    logGapRepulsion (z.val b - z.val a) ≤
      2 * (∑ i, (i.val : ℝ) * (glLogParticleDrift θ z.val i - (θ - 1) / 2)) + logGapDriftOffset n := by
  let A (i j : Fin n) := (i.val : ℝ) * logGapRepulsion (z.val i - z.val j)
  let C (i j : Fin n) := if i = j then (0 : ℝ) else min (i.val : ℝ) (j.val : ℝ)
  let D (i j : Fin n) := A i j + A j i + C i j
  have hdiag (i : Fin n) : A i i = 0 := by simp [A, logGapRepulsion]
  have hgt (i j : Fin n) (hji : j < i) : D i j =
      ((i.val : ℝ) - (j.val : ℝ)) * logGapRepulsion (z.val i - z.val j) := by
    have hjicast : (j.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hji
    have hx : 0 < z.val i - z.val j := sub_pos.mpr (z.property hji)
    unfold D A C
    rw [ite_eq_right hji.ne', min_eq_right hjicast.le,
      show z.val j - z.val i = -(z.val i - z.val j) by ring,
      logGapRepulsion_neg hx.ne']
    ring
  have hsymm (i j : Fin n) : D i j = D j i := by
    by_cases h : i = j
    · subst j
      rfl
    simp only [D, C, ite_eq_right h, ite_eq_right (Ne.symm h), min_comm, add_comm (A i j)]
  have hnon (i j : Fin n) : 0 ≤ D i j := by
    rcases lt_trichotomy j i with h | h | h
    · rw [hgt i j h]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
        (logGapRepulsion_nonneg (sub_nonneg.mpr (z.property.monotone h.le)))
    · subst j
      simp [D, C, hdiag]
    · rw [hsymm, hgt j i h]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
        (logGapRepulsion_nonneg (sub_nonneg.mpr (z.property.monotone h.le)))
  have hd : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
    have h : a.val + 1 ≤ b.val := Nat.succ_le_of_lt hab
    have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
    linarith
  have hpair : logGapRepulsion (z.val b - z.val a) ≤ D b a := by
    rw [hgt b a hab]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd
      (logGapRepulsion_nonneg (sub_nonneg.mpr (z.property.monotone hab.le)))
  have hrows (i : Fin n) : (∑ j, A i j) = (i.val : ℝ) *
      (glLogParticleDrift θ z.val i - (θ - 1) / 2) := by
    have h := Finset.sum_erase_add Finset.univ (A i) (Finset.mem_univ i)
    rw [hdiag, add_zero] at h
    rw [← h]
    simp only [glLogParticleDrift, add_sub_cancel_left, Finset.mul_sum, A, logGapRepulsion]
  have hsum : (∑ i, ∑ j, D i j) =
      2 * (∑ i, (i.val : ℝ) * (glLogParticleDrift θ z.val i - (θ - 1) / 2)) + logGapDriftOffset n := by
    have hflip : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
    simp only [D, Finset.sum_add_distrib, hflip, hrows]
    change _ + _ + logGapDriftOffset n = _
    ring
  rw [← hsum]
  refine hpair.trans ((Finset.single_le_sum (fun j _ => hnon b j) (Finset.mem_univ a)).trans ?_)
  apply Finset.single_le_sum _ (Finset.mem_univ b)
  exact fun i _ => Finset.sum_nonneg fun j _ => hnon i j

/-- The weighted primitive evaluated on a trajectory and its driving path. -/
def logGapBudget (θ : ℝ) (T : Time) (w p : LogRowPath n) : ℝ :=
  2 * (∑ i, (i.val : ℝ) * (p T i - p 0 i - w T i - ((θ - 1) / 2) * (T : ℝ))) +
    logGapDriftOffset n * (T : ℝ)

theorem continuous_logGapBudget (θ : ℝ) (T : Time) (w : LogRowPath n) :
    Continuous (logGapBudget θ T w) := by
  unfold logGapBudget
  fun_prop

private theorem continuous_logGapRepulsion_of_strict (p : StrictLogPathSpace n) {a b : Fin n}
    (hab : a < b) : Continuous (fun r : ℝ => logGapRepulsion (p.val r.toNNReal b - p.val r.toNNReal a)) := by
  have hpath := p.val.continuous.comp continuous_real_toNNReal
  unfold logGapRepulsion
  apply Continuous.inv₀
  · exact (Real.continuous_exp.comp (((continuous_apply b).comp hpath).sub
      ((continuous_apply a).comp hpath))).sub continuous_const
  · intro r
    have hd : 0 < p.val r.toNNReal b - p.val r.toNNReal a :=
      sub_pos.mpr ((strictLogPath p r.toNNReal).property hab)
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)).ne'

/-- On each strict solution trace the gap inverse has a pathwise integral
bound using only finite coordinate increments, the driving path and time. -/
theorem logGapRepulsion_integral_le_budget (θ : ℝ) (T : Time) (p : StrictLogPathSpace n)
    {a b : Fin n} (hab : a < b) :
    (∫ r in (0 : ℝ)..(T : ℝ), logGapRepulsion (p.val r.toNNReal b - p.val r.toNNReal a)) ≤
      logGapBudget θ T (canonicalLogNoisePath θ p) p.val := by
  let c := (θ - 1) / 2
  let g (i : Fin n) (r : ℝ) := glLogParticleDrift θ (p.val r.toNNReal) i - c
  have hg (i : Fin n) : Continuous (g i) :=
    (((continuous_glLogParticleDrift_strict θ i).comp (strictLogPath p).continuous).comp
      continuous_real_toNNReal).sub continuous_const
  have hint (i : Fin n) : IntervalIntegrable (fun r => (i.val : ℝ) * g i r) volume 0 (T : ℝ) :=
    (hg i).intervalIntegrable 0 (T : ℝ) |>.const_mul _
  have hsum : IntervalIntegrable (fun r => ∑ i, (i.val : ℝ) * g i r) volume 0 (T : ℝ) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hg i)).intervalIntegrable 0 (T : ℝ)
  have hright : IntervalIntegrable (fun r => 2 * (∑ i, (i.val : ℝ) * g i r) + logGapDriftOffset n)
      volume 0 (T : ℝ) := (hsum.const_mul _).add intervalIntegrable_const
  have hleft : IntervalIntegrable (fun r => logGapRepulsion (p.val r.toNNReal b - p.val r.toNNReal a))
      volume 0 (T : ℝ) := (continuous_logGapRepulsion_of_strict p hab).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on T.coe_nonneg hleft hright
    (fun r _ => logGapRepulsion_le_weightedDrift θ (strictLogPath p r.toNNReal) hab)
  have hG (i : Fin n) : (∫ r in (0 : ℝ)..(T : ℝ), g i r) = p.val T i - p.val 0 i -
      canonicalLogNoisePath θ p T i - c * (T : ℝ) := by
    have hd : Continuous (fun r : ℝ => glLogParticleDrift θ (p.val r.toNNReal) i) :=
      ((continuous_glLogParticleDrift_strict θ i).comp (strictLogPath p).continuous).comp
        continuous_real_toNNReal
    have h := strictCanonicalLogDriver_equation θ p i T
    rw [strictCanonicalLogDriver_zero, Pi.zero_apply, sub_zero, timeIntegral] at h
    unfold g
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change (p.val T i - p.val 0 i - (∫ r in (0 : ℝ)..(T : ℝ),
      glLogParticleDrift θ (p.val r.toNNReal) i)) = canonicalLogNoisePath θ p T i at h
    linarith
  rw [intervalIntegral.integral_add (hsum.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hint i),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  simp_rw [intervalIntegral.integral_const_mul, hG] at hle
  unfold logGapBudget
  convert hle using 1
  ring

/-- Positive continuous truncations that have value `m+1` at a collision. -/
def cappedLogGapRepulsion (m : ℕ) (u : ℝ) : ℝ :=
  (max (Real.exp u - 1) ((m : ℝ) + 1)⁻¹)⁻¹

theorem continuous_cappedLogGapRepulsion (m : ℕ) : Continuous (cappedLogGapRepulsion m) := by
  unfold cappedLogGapRepulsion
  apply Continuous.inv₀ ((Real.continuous_exp.sub continuous_const).max continuous_const)
  intro u
  have h : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  exact (h.trans_le (le_max_right _ _)).ne'

private theorem cappedLogGapRepulsion_nonneg (m : ℕ) (u : ℝ) : 0 ≤ cappedLogGapRepulsion m u := by
  apply inv_nonneg.mpr
  exact (show 0 ≤ ((m : ℝ) + 1)⁻¹ by positivity).trans (le_max_right _ _)

private theorem cappedLogGapRepulsion_zero (m : ℕ) : cappedLogGapRepulsion m 0 = (m : ℝ) + 1 := by
  have h : 0 ≤ ((m : ℝ) + 1)⁻¹ := by positivity
  simp [cappedLogGapRepulsion, max_eq_right h]

private theorem cappedLogGapRepulsion_le (m : ℕ) {u : ℝ} (hu : 0 < u) :
    cappedLogGapRepulsion m u ≤ logGapRepulsion u := by
  unfold cappedLogGapRepulsion logGapRepulsion
  exact inv_anti₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) (le_max_left _ _)

/-- The collision-capped integrals on a tied-positive limit have one
finite bound independent of the cap. -/
theorem closedLogLimitPath_cappedLogGap_integral_le (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (T : Time) {a b : Fin n} (hab : a < b) (m : ℕ) :
    (∫ r in (0 : ℝ)..(T : ℝ), cappedLogGapRepulsion m
      (closedLogLimitPath θ x hx w r.toNNReal b - closedLogLimitPath θ x hx w r.toNNReal a)) ≤
      logGapBudget θ T w.val (closedLogLimitPath θ x hx w) := by
  let Q (y : Fin n → ℝ) := cappedLogGapRepulsion m (y b - y a)
  have hQ : Continuous Q := (continuous_cappedLogGapRepulsion m).comp
    ((continuous_apply b).sub (continuous_apply a))
  have hI : Continuous (fun p : LogRowPath n => timeIntegral (fun r => Q (p r)) T) :=
    (continuous_path_timeIntegral hQ).comp (continuous_id.prodMk continuous_const)
  have hconv := hI.continuousAt.tendsto.comp (closedLogLimitPath_tendsto θ x hx w)
  have hbconv := (continuous_logGapBudget θ T w.val).continuousAt.tendsto.comp
    (closedLogLimitPath_tendsto θ x hx w)
  refine le_of_tendsto_of_tendsto' hconv hbconv fun k => ?_
  let p := totalCanonicalLogReadout θ (strictLogRowApprox x hx k) w.val
  have hw : canonicalLogNoisePath θ p.val = w.val :=
    canonicalLogNoiseFrom_readout_of_mem θ (strictLogRowApprox x hx k) (mem_iInter.mp w.property k)
  have hcoord : Continuous (fun r : ℝ => Q (p.val.val r.toNNReal)) :=
    hQ.comp (p.val.val.continuous.comp continuous_real_toNNReal)
  have hcoordInt : IntervalIntegrable (fun r : ℝ => Q (p.val.val r.toNNReal)) volume 0 (T : ℝ) :=
    hcoord.intervalIntegrable 0 (T : ℝ)
  have hmono := intervalIntegral.integral_mono_on T.coe_nonneg hcoordInt
    ((continuous_logGapRepulsion_of_strict p.val hab).intervalIntegrable 0 (T : ℝ))
    (fun r _ => cappedLogGapRepulsion_le m (sub_pos.mpr ((strictLogPath p.val r.toNNReal).property hab)))
  have hbound := logGapRepulsion_integral_le_budget θ T p.val hab
  rw [hw] at hbound
  change (∫ r in (0 : ℝ)..(T : ℝ), Q (p.val.val r.toNNReal)) ≤ logGapBudget θ T w.val p.val.val
  exact hmono.trans hbound

private theorem logGap_collision_measure_zero_of_capped (p : LogRowPath n) (T : Time)
    (a b : Fin n) (C : ℝ)
    (h : ∀ m : ℕ, (∫ r in (0 : ℝ)..(T : ℝ), cappedLogGapRepulsion m
      (p r.toNNReal b - p r.toNNReal a)) ≤ C) :
    (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) {r | p r.toNNReal a = p r.toNNReal b} = 0 := by
  let s := Ioc (0 : ℝ) (T : ℝ)
  let E := {r : ℝ | p r.toNNReal a = p r.toNNReal b}
  have hs : MeasurableSet s := measurableSet_Ioc
  have hp := p.continuous.comp continuous_real_toNNReal
  have hE : MeasurableSet E := measurableSet_eq_fun
    ((continuous_apply a).comp hp).measurable ((continuous_apply b).comp hp).measurable
  have hv : volume (s ∩ E) ≠ ∞ := measure_ne_top_of_subset inter_subset_left (by
    unfold s
    exact measure_Ioc_lt_top.ne)
  have hbound (m : ℕ) : volume.real (s ∩ E) * ((m : ℝ) + 1) ≤ C := by
    let K (r : ℝ) := cappedLogGapRepulsion m (p r.toNNReal b - p r.toNNReal a)
    have hK : Continuous K := (continuous_cappedLogGapRepulsion m).comp
      (((continuous_apply b).comp hp).sub ((continuous_apply a).comp hp))
    have hI : IntegrableOn K s := hK.integrableOn_Ioc
    have hJ : IntegrableOn (E.indicator (fun _ => (m : ℝ) + 1)) s := by
      refine Integrable.indicator ?_ hE
      exact integrableOn_const (by unfold s; exact measure_Ioc_lt_top.ne)
    have hle : (∫ r in s, E.indicator (fun _ => (m : ℝ) + 1) r) ≤ ∫ r in s, K r := by
      apply integral_mono hJ hI
      intro r
      by_cases hr : r ∈ E
      · have he : p r.toNNReal a = p r.toNNReal b := hr
        rw [indicator_of_mem hr]
        simp only [K, he, sub_self, cappedLogGapRepulsion_zero, le_rfl]
      · rw [indicator_of_notMem hr]
        exact cappedLogGapRepulsion_nonneg m _
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul] at hle
    have h' : (∫ r in s, K r) ≤ C := by
      simpa only [K, s, intervalIntegral.integral_of_le T.coe_nonneg] using h m
    exact hle.trans h'
  have hz : volume.real (s ∩ E) = 0 := by
    by_contra hn
    have hvp : 0 < volume.real (s ∩ E) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨m, hm⟩ := exists_nat_gt (C / volume.real (s ∩ E))
    have hlt : C < (m : ℝ) * volume.real (s ∩ E) := (div_lt_iff₀ hvp).mp hm
    nlinarith only [hbound m, hlt, hvp]
  rw [Measure.restrict_apply hE, inter_comm]
  exact (measureReal_eq_zero_iff hv).mp hz

/-- The pathwise tied-positive limit spends zero time at any collision.
This time-null statement allows a collision at the initial time. -/
theorem closedLogLimitPath_collision_measure_zero (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (T : Time) {a b : Fin n} (hab : a < b) :
    (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
      {r | closedLogLimitPath θ x hx w r.toNNReal a = closedLogLimitPath θ x hx w r.toNNReal b} = 0 :=
  logGap_collision_measure_zero_of_capped _ T a b _
    (closedLogLimitPath_cappedLogGap_integral_le θ x hx w T hab)

/-- A tied-positive coupled log limit is strictly ordered at almost every
time in each finite window, on every sample of the coupled noise trace. -/
theorem closedLogLimitPath_strict_ae_time (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (T : Time) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      StrictMono (closedLogLimitPath θ x hx w r.toNNReal) := by
  have h (a b : Fin n) : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      a < b → closedLogLimitPath θ x hx w r.toNNReal a ≠ closedLogLimitPath θ x hx w r.toNNReal b := by
    by_cases hab : a < b
    · rw [ae_iff]
      simpa only [hab, true_implies, not_not] using
        closedLogLimitPath_collision_measure_zero θ x hx w T hab
    · exact ae_of_all _ fun _ h => (hab h).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with r hr
  intro a b hab
  exact lt_of_le_of_ne (closedLogLimitPath_monotone θ x hx w r.toNNReal hab.le) (hr a b hab)

private theorem measurableSet_closedLog_pair_tie {a b : Fin n} :
    MeasurableSet {q : LogRowPath n × ℝ | q.1 q.2.toNNReal a = q.1 q.2.toNNReal b} := by
  have h : Continuous (fun q : LogRowPath n × ℝ => q.1 q.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  exact measurableSet_eq_fun ((continuous_apply a).comp h).measurable ((continuous_apply b).comp h).measurable

private theorem closedLogPathProbability_ae_pair_ne (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (T : Time) {a b : Fin n} (hab : a < b) :
    ∀ᵐ p ∂(closedLogPathProbability θ x hx : Measure (LogRowPath n)),
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), p r.toNNReal a ≠ p r.toNNReal b := by
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let P := closedLogNoiseMeasure θ x hx
  let f := closedLogLimitPath θ x hx
  have hf := closedLogLimitPath_measurable θ x hx
  let A : Set (LogRowPath n × ℝ) := {q | q.1 q.2.toNNReal a = q.1 q.2.toNNReal b}
  have hA : MeasurableSet A := measurableSet_closedLog_pair_tie
  have hν : Measurable (fun p : LogRowPath n => ν {r | p r.toNNReal a = p r.toNNReal b}) :=
    (measurable_measure_prodMk_left (ν := ν) hA : Measurable (fun p => ν (Prod.mk p ⁻¹' A)))
  have hzero : MeasurableSet {p : LogRowPath n | ν {r | p r.toNNReal a = p r.toNNReal b} = 0} :=
    measurableSet_eq_fun hν measurable_const
  have hprop : MeasurableSet {p : LogRowPath n | ∀ᵐ r ∂ν, p r.toNNReal a ≠ p r.toNNReal b} := by
    convert hzero using 1
    ext p
    simp only [mem_ofPred_eq, ae_iff, not_not]
  change ∀ᵐ p ∂P.map f, ∀ᵐ r ∂ν, p r.toNNReal a ≠ p r.toNNReal b
  apply (ae_map_iff hf.aemeasurable hprop).mpr
  apply ae_of_all
  intro w
  simpa only [ae_iff, not_not] using closedLogLimitPath_collision_measure_zero θ x hx w T hab

/-- Almost every sampled tied-positive path is strictly ordered at almost
every time in each finite window. -/
theorem closedLogPathProbability_strict_ae_time (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (T : Time) : ∀ᵐ p ∂(closedLogPathProbability θ x hx : Measure (LogRowPath n)),
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), StrictMono (p r.toNNReal) := by
  have h (a b : Fin n) : ∀ᵐ p ∂(closedLogPathProbability θ x hx : Measure (LogRowPath n)),
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), a < b → p r.toNNReal a ≠ p r.toNNReal b := by
    by_cases hab : a < b
    · exact (closedLogPathProbability_ae_pair_ne θ x hx T hab).mono fun _ hp => hp.mono fun _ hr _ => hr
    · exact ae_of_all _ fun _ => ae_of_all _ fun _ h => (hab h).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a), closedLogPathProbability_monotone θ x hx]
    with p hp hmono
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hp a)] with r hr
  intro a b hab
  exact lt_of_le_of_ne (hmono r.toNNReal hab.le) (hr a b hab)

/-- Almost every deterministic time in the window has a strictly ordered
log marginal even from a tied positive start. -/
theorem closedLogPathProbability_ae_strict_marginals (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (T : Time) : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ᵐ p ∂(closedLogPathProbability θ x hx : Measure (LogRowPath n)), StrictMono (p r.toNNReal) := by
  have h (a b : Fin n) : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ᵐ p ∂(closedLogPathProbability θ x hx : Measure (LogRowPath n)),
        a < b → p r.toNNReal a ≠ p r.toNNReal b := by
    by_cases hab : a < b
    · have hA : MeasurableSet {q : LogRowPath n × ℝ | q.1 q.2.toNNReal a ≠ q.1 q.2.toNNReal b} :=
        measurableSet_closedLog_pair_tie.compl
      exact ((Measure.ae_ae_comm hA).mp (closedLogPathProbability_ae_pair_ne θ x hx T hab)).mono
        fun _ hr => hr.mono fun _ hp _ => hp
    · exact ae_of_all _ fun _ => ae_of_all _ fun _ h => (hab h).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with r hr
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hr a), closedLogPathProbability_monotone θ x hx]
    with p hp hmono
  intro a b hab
  exact lt_of_le_of_ne (hmono r.toNNReal hab.le) (hp a b hab)

/-- Each positive-gap repulsion is time-integrable on the tied-positive
coupled limits, using monotone convergence of the continuous caps. -/
theorem closedLogLimitPath_logGapRepulsion_integrable (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (T : Time) {a b : Fin n} (hab : a < b) :
    IntervalIntegrable (fun r : ℝ => logGapRepulsion
      (closedLogLimitPath θ x hx w r.toNNReal b - closedLogLimitPath θ x hx w r.toNNReal a)) volume 0 T := by
  let s := Ioc (0 : ℝ) (T : ℝ)
  let μ := volume.restrict s
  let p := closedLogLimitPath θ x hx w
  let gap (r : ℝ) := p r.toNNReal b - p r.toNNReal a
  let F (r : ℝ) := logGapRepulsion (gap r)
  let K (m : ℕ) (r : ℝ) := cappedLogGapRepulsion m (gap r)
  have hp : Continuous (fun r : ℝ => p r.toNNReal) := p.continuous.comp continuous_real_toNNReal
  have hg : Continuous gap := ((continuous_apply b).comp hp).sub ((continuous_apply a).comp hp)
  have hF : Measurable F := ((Real.continuous_exp.measurable.sub_const 1).inv).comp hg.measurable
  have hK (m : ℕ) : Continuous (K m) := (continuous_cappedLogGapRepulsion m).comp hg
  have hmono (r : ℝ) : Monotone (fun m => ENNReal.ofReal (K m r)) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    change cappedLogGapRepulsion i (gap r) ≤ cappedLogGapRepulsion j (gap r)
    unfold cappedLogGapRepulsion
    apply inv_anti₀
    · exact (show 0 < ((j : ℝ) + 1)⁻¹ by positivity).trans_le (le_max_right _ _)
    · apply max_le_max le_rfl
      apply inv_anti₀ (by positivity)
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
  have hlim : ∀ᵐ r ∂μ, Tendsto (fun m => ENNReal.ofReal (K m r)) atTop (𝓝 (ENNReal.ofReal (F r))) := by
    filter_upwards [closedLogLimitPath_strict_ae_time θ x hx w T] with r hr
    have hd : 0 < gap r := sub_pos.mpr (hr hab)
    have hz : 0 < Real.exp (gap r) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (gap r) - 1)⁻¹
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with m hm
    have hcast : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hle := inv_anti₀ (inv_pos.mpr hz) (hN.trans (hcast.trans (le_add_of_nonneg_right zero_le_one)))
    have hmax : ((m : ℝ) + 1)⁻¹ ≤ Real.exp (gap r) - 1 := by rw [inv_inv] at hle; exact hle
    simp only [K, F, cappedLogGapRepulsion, logGapRepulsion, max_eq_left hmax]
  have htail := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun m => ((hK m).measurable.ennreal_ofReal).aemeasurable)
    (ae_of_all _ hmono) hlim
  have hb (m : ℕ) : (∫⁻ r, ENNReal.ofReal (K m r) ∂μ) ≤ ENNReal.ofReal (logGapBudget θ T w.val p) := by
    have hi : Integrable (K m) μ := (hK m).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun r => cappedLogGapRepulsion_nonneg m (gap r))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [K, gap, p, μ, s, intervalIntegral.integral_of_le T.coe_nonneg] using
      closedLogLimitPath_cappedLogGap_integral_le θ x hx w T hab m
  have hnon : 0 ≤ᵐ[μ] F := ae_of_all _ fun r => logGapRepulsion_nonneg
    (sub_nonneg.mpr (closedLogLimitPath_monotone θ x hx w r.toNNReal hab.le))
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
  refine ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnon).mpr ?_⟩
  exact (le_of_tendsto' htail hb).trans_lt ENNReal.ofReal_lt_top

/-- The full logarithmic drift is integrable through time zero on each
sample of the coupled limiting trace. -/
theorem closedLogLimitPath_glLogParticleDrift_integrable (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (i : Fin n) (T : Time) :
    IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (closedLogLimitPath θ x hx w r.toNNReal) i)
      volume 0 T := by
  let p := closedLogLimitPath θ x hx w
  have hterm (j : Fin n) (hij : j ∈ Finset.univ.erase i) :
      IntervalIntegrable (fun r : ℝ => logGapRepulsion (p r.toNNReal i - p r.toNNReal j)) volume 0 T := by
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hij).1 with hji | hij
    · exact closedLogLimitPath_logGapRepulsion_integrable θ x hx w T hji
    · refine (intervalIntegrable_const.sub
        (closedLogLimitPath_logGapRepulsion_integrable θ x hx w T hij) :
          IntervalIntegrable (fun r : ℝ => -1 - logGapRepulsion (p r.toNNReal j - p r.toNNReal i))
            volume 0 T).congr_ae ?_
      rw [uIoc_of_le T.coe_nonneg]
      filter_upwards [closedLogLimitPath_strict_ae_time θ x hx w T] with r hr
      have hg : 0 < p r.toNNReal j - p r.toNNReal i := sub_pos.mpr (hr hij)
      rw [show p r.toNNReal i - p r.toNNReal j = -(p r.toNNReal j - p r.toNNReal i) by ring,
        logGapRepulsion_neg hg.ne']
  have hInt : IntervalIntegrable (fun r : ℝ => ∑ j ∈ Finset.univ.erase i,
      logGapRepulsion (p r.toNNReal i - p r.toNNReal j)) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
    exact integrable_finsetSum _ fun j hj =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hterm j hj)
  exact intervalIntegrable_const.add hInt

end GLNSpde
