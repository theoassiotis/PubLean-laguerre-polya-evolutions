module

public import OrbitalBeta.Foundations.AlmostSureWeakConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Almost-sure weak convergence with a sample-dependent target.
The exceptional set is reduced using a countable basis of the state space,
finite unions of basis elements, and countably many continuous approximations. -/
@[expose] public section
open MeasureTheory Filter BoundedContinuousFunction TopologicalSpace Set
open scoped Topology NNReal
namespace OrbitalBeta.Foundations

private noncomputable def openApprox {Y : Type*} [TopologicalSpace Y]
    [HasOuterApproxClosed Y] {U : Set Y} (hU : IsOpen U) (k : ℕ) : Y →ᵇ ℝ :=
  1 - ⟨⟨fun y => (hU.isClosed_compl.apprSeq k y : ℝ),
    NNReal.continuous_coe.comp (hU.isClosed_compl.apprSeq k).continuous⟩,
    (hU.isClosed_compl.apprSeq k).map_bounded'⟩

private theorem openApprox_nonneg {Y : Type*} [TopologicalSpace Y]
    [HasOuterApproxClosed Y] {U : Set Y} (hU : IsOpen U) (k : ℕ) (y : Y) :
    0 ≤ openApprox hU k y := by
  change 0 ≤ 1 - (hU.isClosed_compl.apprSeq k y : ℝ)
  exact sub_nonneg.mpr (by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one _ k y)

private theorem openApprox_le_indicator {Y : Type*} [TopologicalSpace Y]
    [HasOuterApproxClosed Y] {U : Set Y} (hU : IsOpen U) (k : ℕ) (y : Y) :
    openApprox hU k y ≤ U.indicator (fun _ => (1 : ℝ)) y := by
  by_cases hy : y ∈ U
  · simp only [Set.indicator_of_mem hy]
    change 1 - (hU.isClosed_compl.apprSeq k y : ℝ) ≤ 1
    exact sub_le_self _ (NNReal.coe_nonneg _)
  · simp only [Set.indicator_of_notMem hy]
    change 1 - (hU.isClosed_compl.apprSeq k y : ℝ) ≤ 0
    rw [HasOuterApproxClosed.apprSeq_apply_eq_one _ k hy]
    norm_num

private theorem tendsto_integral_openApprox {Y : Type*} [TopologicalSpace Y]
    [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {U : Set Y} (hU : IsOpen U) (ν : ProbabilityMeasure Y) :
    Tendsto (fun k => ∫ y, openApprox hU k y ∂(ν : Measure Y)) atTop
      (𝓝 (ν U : ℝ)) := by
  have ht : Tendsto (fun k => ∫ y, openApprox hU k y ∂(ν : Measure Y)) atTop
      (𝓝 (∫ y, U.indicator (fun _ => (1 : ℝ)) y ∂(ν : Measure Y))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro k
      exact (openApprox hU k).continuous.measurable.aestronglyMeasurable
    · exact integrable_const 1
    · intro k
      exact ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (openApprox_nonneg hU k y)]
        exact (openApprox_le_indicator hU k y).trans (by
          by_cases hy : y ∈ U <;> simp [hy])
    · apply ae_of_all
      intro y
      have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hU.isClosed_compl)) y
      have htr := (NNReal.continuous_coe.tendsto _).comp ht
      have hs := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub htr
      change Tendsto (fun k => 1 - (hU.isClosed_compl.apprSeq k y : ℝ)) atTop
        (𝓝 (U.indicator (fun _ => (1 : ℝ)) y))
      have he : U.indicator (fun _ => (1 : ℝ)) y =
          1 - NNReal.toReal (Uᶜ.indicator (fun _ => (1 : ℝ≥0)) y) := by
        by_cases hy : y ∈ U <;> simp [hy]
      rw [he]
      exact hs
  simpa only [integral_indicator_const (1 : ℝ) hU.measurableSet, smul_eq_mul,
    mul_one, ProbabilityMeasure.measureReal_eq_coe_coeFn] using ht

private theorem integral_openApprox_le {Y : Type*} [TopologicalSpace Y]
    [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {U : Set Y} (hU : IsOpen U) (ν : ProbabilityMeasure Y) (k : ℕ) :
    (∫ y, openApprox hU k y ∂(ν : Measure Y)) ≤ (ν U : ℝ) := by
  calc
    _ ≤ ∫ y, U.indicator (fun _ => (1 : ℝ)) y ∂(ν : Measure Y) :=
      integral_mono ((openApprox hU k).integrable _) ((integrable_const 1).indicator hU.measurableSet)
        (openApprox_le_indicator hU k)
    _ = _ := by rw [integral_indicator_const (1 : ℝ) hU.measurableSet]; simp

/-- For a second-countable state space with continuous outer approximations of closed sets,
samplewise convergence of every bounded continuous integral implies almost-sure weak
convergence, even when the target probability measure depends on the sample.
No measurability of the measure-valued maps is needed for this implication. -/
theorem ae_tendsto_probabilityMeasure_random_of_forall_integral
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y]
    [SecondCountableTopology Y] [HasOuterApproxClosed Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure S}
    {νn : ℕ → S → ProbabilityMeasure Y} {ν : S → ProbabilityMeasure Y}
    (h : ∀ g : Y →ᵇ ℝ, ∀ᵐ a ∂μ,
      Tendsto (fun n => ∫ y, g y ∂(νn n a : Measure Y)) atTop
        (𝓝 (∫ y, g y ∂(ν a : Measure Y)))) :
    ∀ᵐ a ∂μ, Tendsto (fun n => νn n a) atTop (𝓝 (ν a)) := by
  classical
  let B := countableBasis Y
  let : Countable B := (countable_countableBasis Y).to_subtype
  let U (T : Finset B) : Set Y := ⋃ b ∈ T, b.val
  have hU (T : Finset B) : IsOpen (U T) := by
    exact isOpen_biUnion fun b _ => (isBasis_countableBasis Y).isOpen b.property
  have ha : ∀ᵐ a ∂μ, ∀ (T : Finset B) (k : ℕ),
      Tendsto (fun n => ∫ y, openApprox (hU T) k y ∂(νn n a : Measure Y)) atTop
        (𝓝 (∫ y, openApprox (hU T) k y ∂(ν a : Measure Y))) := by
    apply ae_all_iff.mpr
    intro T
    apply ae_all_iff.mpr
    intro k
    exact h (openApprox (hU T) k)
  filter_upwards [ha] with a ha
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff
    (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp)) (by isBoundedDefault)).2 ?_
  intro r hr
  obtain ⟨T, hT, hrT, hTG⟩ :=
    (ν a).exists_lt_measure_biUnion_of_isOpen (S := B) (by
      intro V hV y hy
      obtain ⟨b, hb, hyb, hbV⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hV
      exact ⟨b, hb, (isBasis_countableBasis Y).isOpen hb |>.mem_nhds hyb, hbV⟩) hG hr
  let T' : Finset B := T.attach.image fun t => ⟨t.val, hT t.val t.property⟩
  have hEq : U T' = ⋃ t ∈ T, t := by
    ext y
    simp only [U, T', mem_iUnion, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, exists_prop]
    grind
  have hrU : (r : ℝ) < (ν a (U T') : ℝ) := by
    rw [hEq]
    exact_mod_cast hrT
  obtain ⟨k, hk⟩ := ((tendsto_order.mp
    (tendsto_integral_openApprox (hU T') (ν a))).1 _ hrU).exists
  filter_upwards [(tendsto_order.mp (ha T' k)).1 _ hk] with n hn
  have hnr : (r : ℝ) < (νn n a G : ℝ) :=
    hn.trans_le ((integral_openApprox_le (hU T') (νn n a) k).trans
      (by exact_mod_cast ProbabilityMeasure.apply_mono (νn n a) (hEq ▸ hTG)))
  exact_mod_cast hnr

theorem ae_tendsto_probabilityMeasure_random_of_forall_integral_separable
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure S}
    {νn : ℕ → S → ProbabilityMeasure Y} {ν : S → ProbabilityMeasure Y}
    (h : ∀ g : Y →ᵇ ℝ, ∀ᵐ a ∂μ,
      Tendsto (fun n => ∫ y, g y ∂(νn n a : Measure Y)) atTop
        (𝓝 (∫ y, g y ∂(ν a : Measure Y)))) :
    ∀ᵐ a ∂μ, Tendsto (fun n => νn n a) atTop (𝓝 (ν a)) := by
  let : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  exact ae_tendsto_probabilityMeasure_random_of_forall_integral h

end OrbitalBeta.Foundations
