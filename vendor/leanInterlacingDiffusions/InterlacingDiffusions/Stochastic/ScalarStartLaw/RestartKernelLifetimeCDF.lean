module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeFeller
public import InterlacingDiffusions.Analysis.ScalarCDFContinuity

/-! Joint actual killed cumulative continuity from the bounded-test
operator and positive-time absolute continuity. The continuous lower and
upper tests also control a moving terminal threshold. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction ProbabilityTheory
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def cdfRamp (a d : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min 1 (max 0 ((a-z)/d)),
      continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const d))⟩ 1
    (fun x y => by
      change dist (min 1 (max 0 ((a-x)/d))) (min 1 (max 0 ((a-y)/d))) ≤ 1
      rw [Real.dist_eq, abs_le]
      have hx₀ : 0 ≤ min 1 (max 0 ((a-x)/d)) := le_min zero_le_one (le_max_left _ _)
      have hx₁ : min 1 (max 0 ((a-x)/d)) ≤ 1 := min_le_left _ _
      have hy₀ : 0 ≤ min 1 (max 0 ((a-y)/d)) := le_min zero_le_one (le_max_left _ _)
      have hy₁ : min 1 (max 0 ((a-y)/d)) ≤ 1 := min_le_left _ _
      constructor <;> linarith only [hx₀,hx₁,hy₀,hy₁])

private theorem integral_cdfRamp_bounds (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a d : ℝ) (hd : 0 < d) :
    μ.real (Iic (a-d)) ≤ (∫ z, cdfRamp a d z ∂μ) ∧
      (∫ z, cdfRamp a d z ∂μ) ≤ μ.real (Iic a) := by
  let g := cdfRamp a d
  have hg (z : ℝ) : g z = min 1 (max 0 ((a-z)/d)) := rfl
  have h0 (z : ℝ) : 0 ≤ g z := hg z ▸ le_min zero_le_one (le_max_left _ _)
  have h1 (z : ℝ) : g z ≤ 1 := hg z ▸ min_le_left _ _
  have hgI : Integrable g μ := (integrable_const (1 : ℝ)).mono'
    g.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact h1 z)
  have hIndI (w : ℝ) : Integrable ((Iic w).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hmass (w : ℝ) : (∫ z, (Iic w).indicator (fun _ => (1 : ℝ)) z ∂μ) = μ.real (Iic w) := by
    rw [integral_indicator measurableSet_Iic, setIntegral_one_eq_measureReal]
  constructor
  · rw [← hmass]
    apply integral_mono (hIndI _) hgI
    intro z
    by_cases hz : z ∈ Iic (a-d)
    · rw [indicator_of_mem hz, hg]
      have hz' : z ≤ a-d := hz
      have he : 1 ≤ (a-z)/d := (le_div_iff₀ hd).mpr (by linarith only [hz'])
      rw [min_eq_left (he.trans (le_max_right _ _))]
    · rw [indicator_of_notMem hz]
      exact h0 z
  · rw [← hmass]
    apply integral_mono hgI (hIndI _)
    intro z
    by_cases hz : z ∈ Iic a
    · rw [indicator_of_mem hz]
      exact h1 z
    · rw [indicator_of_notMem hz, hg]
      have hz' : a ≤ z := le_of_not_ge hz
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz') hd.le), min_eq_right zero_le_one]

/-- The CDF of a finite measure is continuous at every atom-free threshold. -/
private theorem continuousAt_measureReal_Iic_of_no_atom (μ : Measure ℝ) [IsFiniteMeasure μ]
    (y : ℝ) (hy : μ {y} = 0) : ContinuousAt (fun v => μ.real (Iic v)) y := by
  have hmap (v : ℝ) : (Measure.map (fun z : ℝ => z-v) μ).real (Iic 0) = μ.real (Iic v) := by
    have he : (fun z : ℝ => z-v) ⁻¹' Iic 0 = Iic v := by ext z; simp
    have hm : Measurable (fun z : ℝ => z-v) := measurable_id.sub measurable_const
    rw [measureReal_def, Measure.map_apply hm measurableSet_Iic,
      he, ← measureReal_def]
  have hx : Measure.map (fun z : ℝ => z-y) μ {0} = 0 := by
    have he : (fun z : ℝ => z-y) ⁻¹' {0} = {y} := by ext z; simp [sub_eq_zero]
    have hm : Measurable (fun z : ℝ => z-y) := measurable_id.sub measurable_const
    rw [Measure.map_apply hm (measurableSet_singleton 0),he,hy]
  have h := measureReal_map_Iic_continuousAt (P := μ) (X := fun v z : ℝ => z-v) (t := y) (y := 0)
    (fun _ => (measurable_id.sub measurable_const).aemeasurable)
    (Eventually.of_forall fun _ => (continuous_const.sub continuous_id).continuousAt) hx
  simpa only [hmap] using h

/-- Bounded-test continuity and an atom-free target imply continuity of the
left-inclusive cumulative with both its parameter and threshold varying. -/
private theorem continuousAt_measureReal_Iic_of_tests
    {A : Type*} [TopologicalSpace A] (μ : A → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (x : A) (y : ℝ) (hAtom : μ x {y} = 0)
    (hTest : ∀ g : ℝ →ᵇ ℝ, ContinuousAt (fun x => ∫ z, g z ∂μ x) x) :
    ContinuousAt (fun p : A × ℝ => (μ p.1).real (Iic p.2)) (x,y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm,hCdf⟩ := Metric.continuousAt_iff.mp (continuousAt_measureReal_Iic_of_no_atom (μ x) y hAtom)
    (ε/2) (by positivity)
  let d := m/4
  have hd : 0 < d := by positivity
  let lo := cdfRamp (y-d) d
  let hi := cdfRamp (y+2*d) d
  have hLo : ContinuousAt (fun p : A × ℝ => ∫ z, lo z ∂μ p.1) (x,y) := by
    change ContinuousAt ((fun a : A => ∫ z, lo z ∂μ a) ∘ Prod.fst) (x,y)
    exact (hTest lo).comp continuous_fst.continuousAt
  have hHi : ContinuousAt (fun p : A × ℝ => ∫ z, hi z ∂μ p.1) (x,y) := by
    change ContinuousAt ((fun a : A => ∫ z, hi z ∂μ a) ∘ Prod.fst) (x,y)
    exact (hTest hi).comp continuous_fst.continuousAt
  have hLower := Metric.tendsto_nhds.mp hLo.tendsto (ε/2) (by positivity)
  have hUpper := Metric.tendsto_nhds.mp hHi.tendsto (ε/2) (by positivity)
  have hWindow : ∀ᶠ p : A × ℝ in 𝓝 (x,y), p.2 ∈ Ioo (y-d) (y+d) :=
    continuous_snd.continuousAt.tendsto.eventually
      (isOpen_Ioo.mem_nhds (show y ∈ Ioo (y-d) (y+d) from ⟨by linarith only [hd],by linarith only [hd]⟩))
  have hLclose : |(μ x).real (Iic (y-d-d)) - (μ x).real (Iic y)| < ε/2 := by
    apply hCdf
    rw [Real.dist_eq,abs_lt]
    constructor <;> dsimp [d] <;> linarith only [hm]
  have hUclose : |(μ x).real (Iic (y+2*d)) - (μ x).real (Iic y)| < ε/2 := by
    apply hCdf
    rw [Real.dist_eq,abs_lt]
    constructor <;> dsimp [d] <;> linarith only [hm]
  filter_upwards [hLower,hUpper,hWindow] with p hpL hpU hpW
  have hl : (∫ z, lo z ∂μ p.1) ≤ (μ p.1).real (Iic p.2) :=
    (integral_cdfRamp_bounds (μ p.1) _ _ hd).2.trans
      (measureReal_mono (Iic_subset_Iic.mpr hpW.1.le))
  have hu : (μ p.1).real (Iic p.2) ≤ ∫ z, hi z ∂μ p.1 := by
    have he : p.2 ≤ y+2*d-d := by linarith only [hpW.2]
    exact (measureReal_mono (Iic_subset_Iic.mpr he)).trans (integral_cdfRamp_bounds (μ p.1) _ _ hd).1
  have hl₀ : (μ x).real (Iic (y-d-d)) ≤ ∫ z, lo z ∂μ x := (integral_cdfRamp_bounds (μ x) _ _ hd).1
  have hu₀ : (∫ z, hi z ∂μ x) ≤ (μ x).real (Iic (y+2*d)) := (integral_cdfRamp_bounds (μ x) _ _ hd).2
  rw [Real.dist_eq,abs_lt] at hpL hpU ⊢
  exact ⟨by linarith only [(abs_lt.mp hLclose).1,hpL.1,hl,hl₀],
    by linarith only [(abs_lt.mp hUclose).2,hpU.2,hu,hu₀]⟩

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The actual interior-lifetime killed CDF is jointly continuous in start,
positive observation time and terminal threshold. -/
theorem continuous_cumulative_kernel_posTime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N) :
    Continuous (fun p : (I × {t : ℝ≥0 // 0 < t}) × ℝ =>
      (F.kernel R (p.1.1,p.1.2.val)).real (Iic p.2)) := by
  let K (p : I × {t : ℝ≥0 // 0 < t}) := F.kernel R (p.1,p.2.val)
  let : ∀ p, IsFiniteMeasure (K p) := fun p =>
    ⟨(F.kernel_mass_le_one R (p.1,p.2.val)).trans_lt ENNReal.one_lt_top⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,z⟩
  have hAc : K p ≪ volume :=
    DriftTilt.lifetimeKilledLaw_absolutelyContinuous_of_regular (F.interior p.1) R p.2.property
  have hAtom : K p {z} = 0 := hAc (measure_singleton z)
  exact continuousAt_measureReal_Iic_of_tests K p z hAtom
    (fun g => (F.continuous_integral_kernel_start_posTime R hNull g).continuousAt)

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
