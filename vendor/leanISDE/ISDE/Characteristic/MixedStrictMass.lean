import ISDE.Characteristic.ExactPositiveTimeMass
import ISDE.Characteristic.ProjectedPathSupport

/-! Strictness, zero integrated surplus, and positive-time exact mass pass
from the point starts of arXiv:2408.00717v2, §4.2, to mixtures supported on
strict enhanced initial states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE

/-- The accumulated surplus at one deterministic time is a measurable
observation of the entire enhanced path. -/
theorem measurable_massTimeIntegral_excessParticleMass (t : Time) :
    Measurable (fun p : Path OmegaPlus =>
      massTimeIntegral (fun s => excessParticleMass (p s)) t) := by
  have he : Continuous (fun pr : Path OmegaPlus × ℝ => pr.1 pr.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hI : Measurable (fun p : Path OmegaPlus =>
      ∫ r in Ioc (0 : ℝ) (t : ℝ), excessParticleMass (p r.toNNReal)) :=
    ((measurable_excessParticleMass.comp he.measurable).stronglyMeasurable.integral_prod_right').measurable
  simpa only [massTimeIntegral, intervalIntegral.integral_of_le t.coe_nonneg] using hI

private theorem monotone_massTimeIntegral_excessParticleMass (p : Path OmegaPlus) :
    Monotone (massTimeIntegral (fun s => excessParticleMass (p s))) := by
  intro s t hst
  unfold massTimeIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_excessParticleMass p 0 (s : ℝ))
    (intervalIntegrable_excessParticleMass p (s : ℝ) (t : ℝ))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
    (NNReal.coe_le_coe.mpr hst) (fun r => excessParticleMass_nonneg (p r.toNNReal)))

/-- Integer horizons characterize the vanishing of the whole surplus
primitive, so this is a Borel path event. -/
theorem measurableSet_zeroIntegratedSurplusPaths :
    MeasurableSet {p : Path OmegaPlus |
      ∀ t, massTimeIntegral (fun s => excessParticleMass (p s)) t = 0} := by
  have he : {p : Path OmegaPlus | ∀ t, massTimeIntegral (fun s => excessParticleMass (p s)) t = 0} =
      ⋂ n : ℕ, {p : Path OmegaPlus | massTimeIntegral (fun s => excessParticleMass (p s)) (n : Time) = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => h (n : Time), fun h t => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact le_antisymm ((monotone_massTimeIntegral_excessParticleMass p hn).trans (h n).le)
      (intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
        (fun r => excessParticleMass_nonneg (p r.toNNReal)))
  rw [he]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun
    (measurable_massTimeIntegral_excessParticleMass (n : Time)) measurable_const

private noncomputable def approximateMassOpen (n : ℕ) : Set OmegaPlus :=
  ⋃ k : ℕ, {a | (gamma a : ℝ) < prefixParticleMass k a + 1 / ((n : ℝ) + 1)}

private theorem isOpen_approximateMassOpen (n : ℕ) : IsOpen (approximateMassOpen n) :=
  isOpen_iUnion fun k => isOpen_lt (continuous_subtype_val.comp continuous_gamma)
    ((continuous_prefixParticleMass k).add continuous_const)

private theorem massIsExact_iff_mem_approximateMassOpen (a : OmegaPlus) :
    MassIsExact a ↔ ∀ n, a ∈ approximateMassOpen n := by
  simp only [approximateMassOpen, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro ha n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hI : Ioi ((gamma a : ℝ) - 1 / ((n : ℝ) + 1)) ∈ 𝓝 (mass (particles a)) := by
      apply Ioi_mem_nhds
      change mass (particles a) = (gamma a : ℝ) at ha
      rw [ha]
      linarith only [hε]
    obtain ⟨k, hk⟩ := ((tendsto_prefixParticleMass a).eventually hI).exists
    exact ⟨k, by simpa only [mem_Ioi, sub_lt_iff_lt_add] using hk⟩
  · intro ha
    refine le_antisymm (mass_le_gamma a) ?_
    by_contra! hlt
    have hε : 0 < (gamma a : ℝ) - mass (particles a) := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Iio_mem_nhds hε)).exists
    obtain ⟨k, hk⟩ := ha n
    have hle : prefixParticleMass k a ≤ mass (particles a) :=
      (summable_particles a).sum_le_tsum (Finset.range k) (fun i _ => (particles a).property.2 i)
    have hn' : 1 / ((n : ℝ) + 1) < (gamma a : ℝ) - mass (particles a) := hn
    linarith only [hn', hk, hle]

/-- Exact mass at every positive time is measurable on the compact-open
enhanced path space. -/
theorem measurableSet_positiveExactMassPaths :
    MeasurableSet {p : Path OmegaPlus | ∀ t > 0, MassIsExact (p t)} := by
  have he : {p : Path OmegaPlus | ∀ t > 0, MassIsExact (p t)} =
      ⋂ n : ℕ, {p : Path OmegaPlus | ∀ t > 0, p t ∈ approximateMassOpen n} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, massIsExact_iff_mem_approximateMassOpen]
    exact ⟨fun h n t ht => h t ht n, fun h t ht n => h n t ht⟩
  rw [he]
  exact MeasurableSet.iInter fun n =>
    Finite.measurableSet_pathStaysIn_open_positive_times (isOpen_approximateMassOpen n)

/-- One full-measure event supports strictness at every time, the vanishing
entire surplus primitive, and exact mass at every strictly positive time. -/
theorem ae_strict_surplusZero_pathLaw_of_ae_strict_start {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (m : ProbabilityMeasure OmegaPlus) (hm : ∀ᵐ a ∂m.toMeasure, IsStrict (particles a)) :
    ∀ᵐ p ∂(pathLaw Q m).toMeasure,
      (∀ t, IsStrict (particles (p t))) ∧
      (∀ t, massTimeIntegral (fun s => excessParticleMass (p s)) t = 0) ∧
      (∀ t > 0, MassIsExact (p t)) := by
  have hLaw : (pathLaw Q m).toMeasure = Q.kernel ∘ₘ m.toMeasure := rfl
  rw [hLaw]
  apply Measure.ae_comp_of_ae_ae
    (measurableSet_strictEnhancedPaths.inter
      (measurableSet_zeroIntegratedSurplusPaths.inter measurableSet_positiveExactMassPaths))
  filter_upwards [hm] with a ha
  exact (ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha).and
    (ae_exactMass_positive_of_isScalingLimit F Q hScale a ha)

end ISDE
