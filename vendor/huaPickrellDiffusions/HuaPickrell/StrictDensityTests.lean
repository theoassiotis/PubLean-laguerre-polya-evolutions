module

public import HuaPickrell.KilledDeterminant
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-! Identifying a continuous killed density by tests supported in an open set. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction CompactlySupported

namespace HuaPickrell

theorem isOpen_strictRows (n : ℕ) : IsOpen {z : Fin n → ℝ | StrictMono z} := by
  simp only [StrictMono, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro hij
  exact isOpen_lt (continuous_apply i) (continuous_apply j)

namespace StrictDensityTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A continuous candidate density for a positive measure is pointwise
nonnegative on the open set on which their test integrals agree. -/
theorem nonneg_of_tests (μ ν : Measure E) [IsFiniteMeasureOnCompacts μ]
    [Measure.IsOpenPosMeasure μ] {U : Set E} (hU : IsOpen U)
    {q : E → ℝ} (hq : Continuous q)
    (hTest : ∀ g : E →ᵇ ℝ, (∀ z ∉ U, g z = 0) →
      (∫ z, g z ∂ν) = ∫ z in U, g z * q z ∂μ) {y : E} (hy : y ∈ U) :
    0 ≤ q y := by
  by_contra! hn
  let V := U ∩ {z | q z < 0}
  have hV : IsOpen V := hU.inter (isOpen_lt hq continuous_const)
  obtain ⟨f, hf1, hfC, hfS, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (K := {y})
      isCompact_singleton hV (Set.singleton_subset_iff.mpr ⟨hy, hn⟩)
  let g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous 1
    (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hf01 z).1]; exact (hf01 z).2)
  have hzero : ∀ z ∉ V, g z = 0 := fun z hz =>
    Function.notMem_support.mp (fun h => hz (hfS (subset_tsupport f h)))
  let r := fun z => -(g z * q z)
  have hr : Continuous r := (g.continuous.mul hq).neg
  have hrs : HasCompactSupport r := by
    apply hfC.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro z hz
    by_contra hz'
    apply hz
    change -(g z * q z) = 0
    have hfz : f z = 0 := Function.notMem_support.mp hz'
    change -(f z * q z) = 0
    rw [hfz, zero_mul, neg_zero]
  have hr0 : 0 ≤ r := by
    intro z
    by_cases hz : z ∈ V
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hf01 z).1 hz.2.le)
    · simp [r, hzero z hz]
  have hrp : r y ≠ 0 := by
    change -(f y * q y) ≠ 0
    have he : f y = 1 := hf1 (Set.mem_singleton y)
    simp [he, hn.ne]
  have hpos : 0 < ∫ z, r z ∂μ := hr.integral_pos_of_hasCompactSupport_nonneg_nonzero hrs hr0 hrp
  have hTest' := hTest g (fun z hz => hzero z (fun h => hz h.1))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [hzero z (fun h => hz h.1), zero_mul])] at hTest'
  rw [show (∫ z, r z ∂μ) = -(∫ z, g z * q z ∂μ) from
    integral_neg (fun z => g z * q z)] at hpos
  exact (not_lt_of_ge (integral_nonneg fun z => (hf01 z).1))
    (hTest'.trans_lt (neg_pos.mp hpos))

/-- Equality against bounded continuous tests vanishing off an open set
identifies finite Borel measures carried by that open set. -/
theorem measure_eq_of_open_tests (ν ξ : Measure E) [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    {U : Set E} (hU : IsOpen U) (hν : ν Uᶜ = 0) (hξ : ξ Uᶜ = 0)
    (hTest : ∀ g : E →ᵇ ℝ, (∀ z ∉ U, g z = 0) → (∫ z, g z ∂ν) = ∫ z, g z ∂ξ) :
    ν = ξ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g := f.toBoundedContinuousFunction
  by_cases hE : Uᶜ = ∅
  · exact hTest g fun z hz => (show z ∉ (∅ : Set E) by simp) (hE ▸ hz) |>.elim
  have hNE : (Uᶜ : Set E).Nonempty := Set.nonempty_iff_ne_empty.mpr hE
  let χ := fun (j : ℕ) (z : E) => min 1 ((j : ℝ) * Metric.infDist z Uᶜ)
  have hχcont (j : ℕ) : Continuous (χ j) :=
    continuous_const.min ((Metric.continuous_infDist_pt _).const_mul _)
  have hχ (j : ℕ) (z : E) : χ j z ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg), min_le_left _ _⟩
  let G (j : ℕ) : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => g z * χ j z) (g.continuous.mul (hχcont j)) ‖g‖ (fun z => by
      rw [norm_mul, Real.norm_eq_abs (χ j z), abs_of_nonneg (hχ j z).1]
      exact (mul_le_mul_of_nonneg_left (hχ j z).2 (norm_nonneg _)).trans_eq
        (mul_one _ : ‖g z‖ * 1 = _ ) |>.trans (g.norm_coe_le_norm z))
  have hχzero (j : ℕ) (z : E) (hz : z ∉ U) : G j z = 0 := by
    change g z * min 1 ((j : ℝ) * Metric.infDist z Uᶜ) = 0
    rw [Metric.infDist_zero_of_mem hz, mul_zero, min_eq_right zero_le_one, mul_zero]
  have hPoint (z : E) (hz : z ∈ U) :
      Tendsto (fun j : ℕ => G j z) atTop (𝓝 (g z)) := by
    have hpos := (hU.isClosed_compl.notMem_iff_infDist_pos hNE).mp
      (show z ∉ Uᶜ from not_not_intro hz)
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / Metric.infDist z Uᶜ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with j hj
    have h : 1 ≤ (j : ℝ) * Metric.infDist z Uᶜ :=
      (div_le_iff₀ hpos).mp (hN.trans (by exact_mod_cast hj))
    change g z = g z * min 1 ((j : ℝ) * Metric.infDist z Uᶜ)
    rw [min_eq_left h, mul_one]
  have lim {η : Measure E} [IsFiniteMeasure η] (hη : η Uᶜ = 0) :
      Tendsto (fun j : ℕ => ∫ z, G j z ∂η) atTop (𝓝 (∫ z, g z ∂η)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    · exact fun j => (G j).continuous.aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact Eventually.of_forall fun z => by
        change ‖g z * χ j z‖ ≤ ‖g‖
        rw [norm_mul, Real.norm_eq_abs (χ j z), abs_of_nonneg (hχ j z).1]
        exact (mul_le_mul_of_nonneg_left (hχ j z).2 (norm_nonneg _)).trans
          (by simpa using g.norm_coe_le_norm z)
    · exact (ae_iff.mpr hη).mono fun z hz => hPoint z hz
  apply tendsto_nhds_unique (lim hν)
  have he : (fun j : ℕ => ∫ z, G j z ∂ν) = (fun j : ℕ => ∫ z, G j z ∂ξ) :=
    funext fun j => hTest (G j) (hχzero j)
  rw [he]
  exact lim hξ

/-- The tested continuous density is the Radon–Nikodym density of the actual finite
measure, after restricting the reference measure to the open set. -/
theorem measure_eq_withDensity_of_open_tests (μ ν : Measure E) [IsFiniteMeasure ν]
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ] [Measure.IsOpenPosMeasure μ]
    {U : Set E} (hU : IsOpen U) (hν : ν Uᶜ = 0)
    {q : E → ℝ} (hq : Continuous q) (hqi : IntegrableOn q U μ)
    (hTest : ∀ g : E →ᵇ ℝ, (∀ z ∉ U, g z = 0) →
      (∫ z, g z ∂ν) = ∫ z in U, g z * q z ∂μ) :
    (∀ y ∈ U, 0 ≤ q y) ∧ ν = (μ.restrict U).withDensity (fun z => ENNReal.ofReal (q z)) := by
  have h0 (y : E) (hy : y ∈ U) : 0 ≤ q y := nonneg_of_tests μ ν hU hq hTest hy
  let ξ := (μ.restrict U).withDensity (fun z => ENNReal.ofReal (q z))
  have hq0 : 0 ≤ᵐ[μ.restrict U] q := (ae_restrict_mem hU.measurableSet).mono h0
  let : IsFiniteMeasure ξ := ⟨by
    change ((μ.restrict U).withDensity (fun z => ENNReal.ofReal (q z))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi hq0]
    exact ENNReal.ofReal_lt_top⟩
  have hξ : ξ Uᶜ = 0 := by
    unfold ξ
    rw [withDensity_apply _ hU.measurableSet.compl, Measure.restrict_restrict hU.measurableSet.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  refine ⟨h0, measure_eq_of_open_tests ν ξ hU hν hξ (fun g hg => ?_)⟩
  rw [hTest g hg]
  unfold ξ
  rw [integral_withDensity_eq_integral_toReal_smul hq.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hq0] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_comm]

end StrictDensityTests

end HuaPickrell
