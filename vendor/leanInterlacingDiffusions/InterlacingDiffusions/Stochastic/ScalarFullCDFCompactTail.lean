module

public import InterlacingDiffusions.Stochastic.CompactHorizonMoments
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitClock
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! Actual exterior CDF tails from compact scalar exit moments. The law is the
full pushforward on EReal, including all finite and infinite endpoint atoms.
The only link to the compact producer is actual before-exit path agreement. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Literal full scalar CDF, with both possible infinite endpoints retained. -/
def fullScalarCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → EReal) (t : ℝ≥0) (v : ℝ) : ℝ :=
  (Measure.map (X t) P).real (Iic (v:EReal))

lemma fullScalarCDF_mem_unitInterval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EReal) (t : ℝ≥0) (v : ℝ) :
    fullScalarCDF P X t v ∈ Icc 0 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

namespace ScalarCompactHorizonFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)
  {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l<x) (hxu : x<u) (hI : Icc l u ⊆ I)
  (X : ℝ≥0 → Ω → EReal)
  (hmatch : ∀ᵐω ∂P, ∀s : ℝ≥0, (s:WithTop ℝ≥0)<F.exitTime ω → X s ω=(F.path s ω:EReal))

include R hlx hxu hI hmatch

/-- Uniform exterior lower-tail event containment. Endpoint atoms remain in
the full event X_t≤v. -/
theorem full_lower_event_le_exit (t : ℝ≥0) (v : ℝ) (hv : v≤l) :
    ∀ᵐω ∂P, X t ω≤(v:EReal) → F.exitTime ω≤(t:WithTop ℝ≥0) := by
  filter_upwards [hmatch,F.before_exit_positive R hlx hxu hI] with ω hm hp htail
  by_contra hnot
  have ht : (t:WithTop ℝ≥0)<F.exitTime ω := lt_of_not_ge hnot
  have hpos := hp t ht
  change 0<min (F.path t ω-l) (u-F.path t ω) at hpos
  rw [hm t ht] at htail
  have hle : F.path t ω≤v := EReal.coe_le_coe_iff.mp htail
  have hleft := (lt_min_iff.mp hpos).1
  linarith

/-- Uniform exterior upper-tail event containment, with the strict inequality
that is exactly complementary to the full Iic CDF. -/
theorem full_upper_event_le_exit (t : ℝ≥0) (v : ℝ) (hv : u≤v) :
    ∀ᵐω ∂P, (v:EReal)<X t ω → F.exitTime ω≤(t:WithTop ℝ≥0) := by
  filter_upwards [hmatch,F.before_exit_positive R hlx hxu hI] with ω hm hp htail
  by_contra hnot
  have ht : (t:WithTop ℝ≥0)<F.exitTime ω := lt_of_not_ge hnot
  have hpos := hp t ht
  change 0<min (F.path t ω-l) (u-F.path t ω) at hpos
  rw [hm t ht] at htail
  have hlt : v<F.path t ω := EReal.coe_lt_coe_iff.mp htail
  have hright := (lt_min_iff.mp hpos).2
  linarith

/-- The literal B-row CDF difference is bounded by actual compact exit
probability, uniformly at every threshold outside the fixed compact interval. -/
theorem full_cdf_error_le_exit (hXm : ∀t, AEMeasurable (X t) P)
    (t : ℝ≥0) (v : ℝ) (hv : v≤l ∨ u≤v) :
    |fullScalarCDF P X t v - (if x≤v then 1 else 0)| ≤
      P.real {ω | F.exitTime ω≤(t:WithTop ℝ≥0)} := by
  have hCDF := fullScalarCDF_mem_unitInterval P X t v
  rcases hv with hv | hv
  · rw [ite_eq_right (by linarith),sub_zero,abs_of_nonneg hCDF.1]
    unfold fullScalarCDF
    rw [measureReal_def,Measure.map_apply_of_aemeasurable (hXm t) measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (F.full_lower_event_le_exit R hlx hxu hI X hmatch t v hv))
  · rw [ite_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr hCDF.2)]
    have htail : 1-fullScalarCDF P X t v = (Measure.map (X t) P).real (Ioi (v:EReal)) := by
      rw [← compl_Iic,measureReal_compl measurableSet_Iic]
      simp [fullScalarCDF]
    have hneg : -(fullScalarCDF P X t v-1)=1-fullScalarCDF P X t v := by ring
    rw [hneg,htail,measureReal_def,Measure.map_apply_of_aemeasurable (hXm t) measurableSet_Ioi]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (F.full_upper_event_le_exit R hlx hxu hI X hmatch t v hv))

/-- All polynomial exterior CDF-tail orders of the actual full scalar law.
The constants are uniform in t and in the exterior threshold. -/
theorem exists_full_cdf_moment_tails (hXm : ∀t, AEMeasurable (X t) P) :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀(m : ℕ) (t : ℝ≥0) (v : ℝ), v≤l ∨ u≤v →
      (min (x-l) (u-x))^(2*m) * |fullScalarCDF P X t v-(if x≤v then 1 else 0)| ≤
        K m*(t:ℝ)^m := by
  obtain ⟨K,hK,hbounds⟩ := F.exists_common_exit_moment_tails R hlx hxu hI
  refine ⟨K,hK,?_⟩
  intro m t v hv
  exact (mul_le_mul_of_nonneg_left (F.full_cdf_error_le_exit R hlx hxu hI X hmatch hXm t v hv)
    (by positivity)).trans (hbounds m t)

/-- Ordinary O(t^m) form, with the positive initial boundary distance absorbed
into the derived constants. Uniformity in the exterior threshold is literal. -/
theorem exists_full_cdf_polynomial_tails (hXm : ∀t, AEMeasurable (X t) P) :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀(m : ℕ) (t : ℝ≥0) (v : ℝ), v≤l ∨ u≤v →
      |fullScalarCDF P X t v-(if x≤v then 1 else 0)| ≤ K m*(t:ℝ)^m := by
  obtain ⟨K,hK,hbounds⟩ := F.exists_full_cdf_moment_tails R hlx hxu hI X hmatch hXm
  let d := min (x-l) (u-x)
  have hd : 0<d := lt_min (sub_pos.mpr hlx) (sub_pos.mpr hxu)
  refine ⟨fun m => K m/d^(2*m),fun m => div_nonneg (hK m) (by positivity),?_⟩
  intro m t v hv
  have h := hbounds m t v hv
  calc
    _ ≤ (K m*(t:ℝ)^m)/d^(2*m) := (le_div_iff₀ (by positivity : 0<d^(2*m))).mpr (by nlinarith only [h])
    _ = _ := by ring

/-- The literal speed-weighted B entry approaches its correct step entry.
The index indicator β cancels exactly, so the same result applies to both the
unequal ≤ and equal < matrix conventions. It does not assert a B entry itself
vanishes when its index indicator differs from the threshold step. -/
theorem exists_full_B_row_polynomial_tails (hXm : ∀t, AEMeasurable (X t) P)
    (mhat : ℝ → ℝ) :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀(m : ℕ) (t : ℝ≥0) (v β : ℝ), v≤l ∨ u≤v →
      |mhat v*(fullScalarCDF P X t v-β)-mhat v*((if x≤v then 1 else 0)-β)| ≤
        |mhat v| *K m*(t:ℝ)^m := by
  obtain ⟨K,hK,hbounds⟩ := F.exists_full_cdf_polynomial_tails R hlx hxu hI X hmatch hXm
  refine ⟨K,hK,?_⟩
  intro m t v β hv
  have heq : mhat v*(fullScalarCDF P X t v-β)-mhat v*((if x≤v then 1 else 0)-β) =
      mhat v*(fullScalarCDF P X t v-(if x≤v then 1 else 0)) := by ring
  rw [heq,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hbounds m t v hv) (abs_nonneg _)).trans_eq (by ring)

/-- An explicitly supplied full transition law is consumed only through its
actual pushforward equality. All its endpoint atoms are kept. -/
theorem exists_full_law_cdf_polynomial_tails (hXm : ∀t, AEMeasurable (X t) P)
    (μ : ℝ≥0 → Measure EReal) (hLaw : ∀t, μ t=Measure.map (X t) P) :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀(m : ℕ) (t : ℝ≥0) (v : ℝ), v≤l ∨ u≤v →
      |(μ t).real (Iic (v:EReal))-(if x≤v then 1 else 0)| ≤ K m*(t:ℝ)^m := by
  simpa only [hLaw,fullScalarCDF] using
    F.exists_full_cdf_polynomial_tails R hlx hxu hI X hmatch hXm

end ScalarCompactHorizonFamily
end InterlacingDiffusions.Stochastic
