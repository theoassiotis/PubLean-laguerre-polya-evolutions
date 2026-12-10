module

public import GLNSpde.Finite.LogGapOccupation

/-! On an interval where the tied-positive limiting trajectory is simple,
the same driving path gives the exact additive log equation. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal Topology

namespace GLNSpde

open Draft

variable {n : ℕ}

/-- Retain a finite logarithmic path window, hold the endpoint fixed
after its right edge, and view the resulting simple path on its strict
carrier. -/
def strictLogWindow (p : LogRowPath n) (s t : Time) (hst : s ≤ t)
    (hp : ∀ u ∈ Icc s t, StrictMono (p u)) : StrictLogPathSpace n :=
  ⟨p.comp ⟨fun u => min (s + u) t, by fun_prop⟩, fun u => hp _
    ⟨le_min (le_self_add) hst, min_le_right _ _⟩⟩

private theorem timeIntegral_strictLogWindow (θ : ℝ) (i : Fin n) (p : LogRowPath n)
    (s t : Time) (hst : s ≤ t) (hp : ∀ u ∈ Icc s t, StrictMono (p u)) :
    timeIntegral (fun r => glLogParticleDrift θ (strictLogPath (strictLogWindow p s t hst hp) r).val i)
      (t-s) = ∫ r in (s : ℝ)..(t : ℝ), glLogParticleDrift θ (p r.toNNReal) i := by
  let g (r : ℝ) := glLogParticleDrift θ (p r.toNNReal) i
  have hs' : (s : ℝ) + ((t-s : Time) : ℝ) = (t : ℝ) := by
    exact_mod_cast add_tsub_cancel_of_le hst
  unfold timeIntegral
  calc
    _ = ∫ r in (0 : ℝ)..((t-s : Time) : ℝ), g ((s : ℝ) + r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (NNReal.coe_nonneg (t-s))] at hr
      have hr' : s + r.toNNReal ≤ t := by
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_add, Real.coe_toNNReal r hr.1, ← hs']
        exact add_le_add_right hr.2 _
      have hsum : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr.1), NNReal.coe_add,
          Real.coe_toNNReal _ hr.1]
      change glLogParticleDrift θ (p (min (s + r.toNNReal) t)) i = g ((s : ℝ) + r)
      rw [min_eq_left hr']
      change _ = glLogParticleDrift θ (p ((s : ℝ) + r).toNNReal) i
      rw [hsum]
    _ = _ := by rw [intervalIntegral.integral_comp_add_left g, add_zero, hs']

private theorem strictCanonicalLog_intervalEquation (θ : ℝ) (p : StrictLogPathSpace n)
    (i : Fin n) (s t : Time) :
    (∫ r in (s : ℝ)..(t : ℝ), glLogParticleDrift θ (p.val r.toNNReal) i) =
      p.val t i - p.val s i - (canonicalLogNoisePath θ p t i - canonicalLogNoisePath θ p s i) := by
  have hS := strictCanonicalLogDriver_equation θ p i s
  have hT := strictCanonicalLogDriver_equation θ p i t
  simp only [timeIntegral, strictCanonicalLogDriver_zero, Pi.zero_apply, sub_zero] at hS hT
  change (p.val s i - p.val 0 i - (∫ r in (0 : ℝ)..(s : ℝ),
    glLogParticleDrift θ (p.val r.toNNReal) i)) = canonicalLogNoisePath θ p s i at hS
  change (p.val t i - p.val 0 i - (∫ r in (0 : ℝ)..(t : ℝ),
    glLogParticleDrift θ (p.val r.toNNReal) i)) = canonicalLogNoisePath θ p t i at hT
  have hI : Continuous (fun r : ℝ => glLogParticleDrift θ (p.val r.toNNReal) i) :=
    ((continuous_glLogParticleDrift_strict θ i).comp (strictLogPath p).continuous).comp continuous_real_toNNReal
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (p.val r.toNNReal) i) volume 0 s from
      hI.intervalIntegrable 0 s) (hI.intervalIntegrable (s : ℝ) (t : ℝ))
  linarith only [hS, hT, hAdd]

/-- The limiting log path satisfies its additive equation on every
compact interval on which it is strictly ordered. -/
theorem closedLogLimitPath_equation_on_separated_window (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (i : Fin n) {s t : Time} (hst : s ≤ t)
    (hstrict : ∀ u ∈ Icc s t, StrictMono (closedLogLimitPath θ x hx w u)) :
    (∫ r in (s : ℝ)..(t : ℝ), glLogParticleDrift θ (closedLogLimitPath θ x hx w r.toNNReal) i) =
      closedLogLimitPath θ x hx w t i - closedLogLimitPath θ x hx w s i - (w.val t i - w.val s i) := by
  let p := closedLogLimitPath θ x hx w
  let q (k : ℕ) := totalCanonicalLogReadout θ (strictLogRowApprox x hx k) w.val
  have hqconv : Tendsto (fun k => (q k).val.val) atTop (𝓝 p) := closedLogLimitPath_tendsto θ x hx w
  have hn (k : ℕ) : canonicalLogNoisePath θ (q k).val = w.val :=
    canonicalLogNoiseFrom_readout_of_mem θ _ (mem_iInter.mp w.property k)
  let Q (k : ℕ) := strictLogWindow (q k).val.val s t hst (fun u _ => ((q k).val.property u))
  let P := strictLogWindow p s t hst hstrict
  have hQ : Tendsto Q atTop (𝓝 P) := by
    apply tendsto_subtype_rng.mpr
    let c : C(Time, Time) := ⟨fun u => min (s+u) t, by fun_prop⟩
    exact (ContinuousMap.continuous_precomp c).continuousAt.tendsto.comp hqconv
  have hI : Continuous (fun q : StrictLogPathSpace n => timeIntegral
      (fun r => glLogParticleDrift θ (strictLogPath q r).val i) (t-s)) :=
    ((continuous_path_timeIntegral (continuous_glLogParticleDrift_strict θ i)).comp
      (continuous_id.prodMk continuous_const)).comp (continuous_strictLogPath n)
  have hlim₁ : Tendsto (fun k => ∫ r in (s : ℝ)..(t : ℝ),
      glLogParticleDrift θ ((q k).val.val r.toNNReal) i) atTop
        (𝓝 (∫ r in (s : ℝ)..(t : ℝ), glLogParticleDrift θ (p r.toNNReal) i)) := by
    have h := hI.continuousAt.tendsto.comp hQ
    simp only [Function.comp_def, Q, P, timeIntegral_strictLogWindow] at h
    exact h
  have hC : Continuous (fun q : LogRowPath n => q t i - q s i - (w.val t i - w.val s i)) := by fun_prop
  have hlim₂ := hC.continuousAt.tendsto.comp hqconv
  apply tendsto_nhds_unique hlim₁
  refine hlim₂.congr' (Eventually.of_forall fun k => ?_)
  have he := strictCanonicalLog_intervalEquation θ (q k).val i s t
  rw [hn k] at he
  exact he.symm

/-- A sample that is simple throughout `(0,T]` satisfies the logarithmic
equation from time zero, even when the start has ties. The integrable
initial singularity is removed by taking the left endpoint to zero. -/
theorem closedLogLimitPath_equation_of_strict_after_zero (θ : ℝ) (x : Fin n → ℝ) (hx : Monotone x)
    (w : ClosedLogNoiseSpace θ x hx) (i : Fin n) (T : Time)
    (hstrict : ∀ u ∈ Ioc 0 T, StrictMono (closedLogLimitPath θ x hx w u)) :
    closedLogLimitPath θ x hx w T i - x i -
      timeIntegral (fun r => glLogParticleDrift θ (closedLogLimitPath θ x hx w r) i) T =
        w.val T i - w.val 0 i := by
  let p := closedLogLimitPath θ x hx w
  have h0 : p 0 = x := closedLogLimitPath_initial θ x hx w
  by_cases hT : T = 0
  · subst T
    simp [closedLogLimitPath_initial, timeIntegral]
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hT)
  let S (k : ℕ) : Time := ((T : ℝ) / ((k : ℝ) + 1)).toNNReal
  have hSpos (k : ℕ) : 0 < S k := Real.toNNReal_pos.mpr (div_pos hTpos (by positivity))
  have hST (k : ℕ) : S k ≤ T := by
    have hk : 0 ≤ (k : ℝ) := by positivity
    exact Real.toNNReal_le_iff_le_coe.mpr (div_le_self T.coe_nonneg (by linarith only [hk]))
  have hSlim : Tendsto S atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T : ℝ))
    have h' : Tendsto (fun k : ℕ => (T : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h
    simpa only [S, Function.comp_def, Real.toNNReal_zero] using
      continuous_real_toNNReal.continuousAt.tendsto.comp h'
  let D (r : Time) := glLogParticleDrift θ (p r) i
  let R (u : Time) := timeIntegral D u
  have hD (u : Time) : IntervalIntegrable (fun r : ℝ => D r.toNNReal) volume 0 (u : ℝ) :=
    closedLogLimitPath_glLogParticleDrift_integrable θ x hx w i u
  have hR : Continuous R :=
    (intervalIntegral.continuous_primitive (intervalIntegrable_timeExtension hD) 0).comp NNReal.continuous_coe
  let L (s : Time) := p T i - p s i - (R T - R s) - (w.val T i - w.val s i)
  have hL : Continuous L := by
    have hp : Continuous (fun s : Time => p s i) := (continuous_apply i).comp p.continuous
    have hw : Continuous (fun s : Time => w.val s i) := (continuous_apply i).comp w.val.continuous
    exact ((continuous_const.sub hp).sub (continuous_const.sub hR)).sub (continuous_const.sub hw)
  have hSzero (k : ℕ) : L (S k) = 0 := by
    have h := closedLogLimitPath_equation_on_separated_window θ x hx w i (hST k)
      (fun u hu => hstrict u ⟨(hSpos k).trans_le hu.1, hu.2⟩)
    have hadd : R (S k) + (∫ r in (S k : ℝ)..(T : ℝ), D r.toNNReal) = R T :=
      intervalIntegral.integral_add_adjacent_intervals (hD (S k)) ((hD (S k)).symm.trans (hD T))
    change (∫ r in (S k : ℝ)..(T : ℝ), D r.toNNReal) =
      p T i - p (S k) i - (w.val T i - w.val (S k) i) at h
    change p T i - p (S k) i - (R T - R (S k)) - (w.val T i - w.val (S k) i) = 0
    linarith only [h, hadd]
  have hlim : Tendsto (fun k => L (S k)) atTop (𝓝 (L 0)) := hL.continuousAt.tendsto.comp hSlim
  have hz : L 0 = 0 := tendsto_nhds_unique hlim (by simp only [hSzero]; exact tendsto_const_nhds)
  change p T i - p 0 i - (timeIntegral D T - timeIntegral D 0) - (w.val T i - w.val 0 i) = 0 at hz
  simp only [h0, timeIntegral, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero] at hz
  change p T i - x i - timeIntegral D T = w.val T i - w.val 0 i
  simp only [timeIntegral]
  linarith only [hz]

end GLNSpde
