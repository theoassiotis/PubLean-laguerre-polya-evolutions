module

public import InterlacingDiffusions.Stochastic.ScalarGaussianSmallInterval
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic

/-! A fixed-time event of a unit-noise process with bounded drift is null
when its endpoint is specified. The proof only needs deterministic
pre-terminal Brownian increments independent of the past. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- An event forcing the final increment into a past-measurable interval
of radius proportional to its duration has probability zero. -/
theorem brownian_event_null_of_increment_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ℱ : Filtration ℝ≥0 mΩ}
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    {A : Set Ω} {t : ℝ≥0} (ht : 0 < t) {U : ℝ≥0 → Ω → ℝ}
    (hU : ∀ s, Measurable[ℱ s] (U s)) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s < t, ∀ᵐ ω ∂P, ω ∈ A →
      |(B t ω-B s ω)-U s ω| ≤ K*((t : ℝ)-(s : ℝ))) :
    P A = 0 := by
  have hest (s : ℝ≥0) (hst : s < t) :
      P A ≤ ENNReal.ofReal (2*K*Real.sqrt ((t : ℝ)-(s : ℝ))) := by
    let Z : Ω → ℝ := fun ω => B t ω-B s ω
    let v : ℝ≥0 := nndist (t : ℝ) (s : ℝ)
    have hv' : (v : ℝ) = (t : ℝ)-(s : ℝ) := by
      change dist (t : ℝ) (s : ℝ) = _
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst.le))]
    have hv : 0 < v := by
      change 0 < (v : ℝ)
      rw [hv']
      exact sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst)
    have hZ : Measurable Z := ((hBa t).mono (ℱ.le t)).measurable.sub
      ((hBa s).mono (ℱ.le s)).measurable
    have hUs : Measurable (U s) := (hU s).mono (ℱ.le s) le_rfl
    have hId : IndepFun (U s) Z P := by
      change Indep (MeasurableSpace.comap (U s) inferInstance)
        (MeasurableSpace.comap Z inferInstance) P
      exact indep_of_indep_of_le_left (hind s t hst.le).symm (measurable_iff_comap_le.mp (hU s))
    have hG : Measure.map Z P = gaussianReal 0 v := (hB.toIsPreBrownianReal.hasLaw_sub t s).map_eq
    have hSmall := independent_gaussian_small_interval hUs hZ hId hv hG hK
    rw [hv'] at hSmall
    exact (measure_mono_ae (hbound s hst)).trans hSmall
  have ht' : 0 < (t : ℝ) := ht
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (2*K*Real.sqrt r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (2*K*Real.sqrt r)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)
    simpa only [Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero] using ((hc.continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := Ioi (0 : ℝ))).tendsto
  have hle : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), P A ≤ ENNReal.ofReal (2*K*Real.sqrt r) := by
    filter_upwards [Ioo_mem_nhdsGT ht'] with r hr
    let s : ℝ≥0 := ⟨(t : ℝ)-r,sub_nonneg.mpr hr.2.le⟩
    have hs : s < t := sub_lt_self _ hr.1
    have hd : (t : ℝ)-(s : ℝ) = r := by change (t : ℝ) - ((t : ℝ) - r) = r; ring
    simpa only [hd] using hest s hs
  exact le_antisymm (ge_of_tendsto hlim hle) bot_le

end InterlacingDiffusions.Stochastic
