module

public import InterlacingDiffusions.Stochastic.GaussianCoefficientBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! An actual continuous Gaussian-coefficient Schauder series. Its almost-sure
uniform convergence is proved from the constructed Gaussian coefficient bounds.
The formula is intended on [0,1]; outside that interval it only gives a linear
extension. Identification of its unit-interval covariance with min(s,t), and
hence the unit-interval Brownian law,
remains a separate mathematical edge. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic

/-- Unit-height continuous triangular hat supported on [0,1]. -/
def schauderHat (u : ℝ) : ℝ := max 0 (1 - |2 * u - 1|)

theorem continuous_schauderHat : Continuous schauderHat := by
  unfold schauderHat
  fun_prop

theorem schauderHat_nonneg (u : ℝ) : 0 ≤ schauderHat u := le_max_left _ _

theorem norm_schauderHat_le_one (u : ℝ) : ‖schauderHat u‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (schauderHat_nonneg u)]
  exact max_le (by norm_num) (by linarith [abs_nonneg (2 * u - 1)])

theorem schauderHat_nonzero_mem {u : ℝ} (hu : schauderHat u ≠ 0) : 0 < u ∧ u < 1 := by
  have hp : 0 < schauderHat u := lt_of_le_of_ne (schauderHat_nonneg u) (Ne.symm hu)
  have hpos : 0 < 1 - |2 * u - 1| := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
  have ha : |2 * u - 1| < 1 := by linarith
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ha
  constructor <;> linarith

/-- Distinct integer translates of the hat have disjoint nonzero supports. -/
theorem schauderHat_translate_disjoint (u : ℝ) (i j : ℕ) (hij : i ≠ j)
    (hi : schauderHat (u - i) ≠ 0) : schauderHat (u - j) = 0 := by
  by_contra hj
  obtain ⟨hi₀, hi₁⟩ := schauderHat_nonzero_mem hi
  obtain ⟨hj₀, hj₁⟩ := schauderHat_nonzero_mem hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith
  · have hgap : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith

/-- The disjoint hats produce a dimension-free bound for a literal finite
weighted hat sum. -/
theorem norm_sum_schauderHat_le {N : ℕ} (a : Fin N → ℝ) (u B : ℝ)
    (hB : 0 ≤ B) (ha : ∀ k, ‖a k‖ ≤ B) :
    ‖∑ k : Fin N, a k * schauderHat (u - k)‖ ≤ B := by
  classical
  by_cases hex : ∃ k : Fin N, schauderHat (u - k) ≠ 0
  · obtain ⟨k, hk⟩ := hex
    have heq : (∑ j : Fin N, a j * schauderHat (u - j)) = a k * schauderHat (u - k) := by
      apply Finset.sum_eq_single k
      · intro j _ hjk
        have hkj : (k : ℕ) ≠ j := fun h => hjk (Fin.ext h.symm)
        rw [schauderHat_translate_disjoint u k j hkj hk, mul_zero]
      · simp
    rw [heq, norm_mul]
    calc
      _ ≤ B * 1 := mul_le_mul (ha k) (norm_schauderHat_le_one _) (norm_nonneg _) hB
      _ = _ := mul_one _
  · have hz : ∀ k : Fin N, schauderHat (u - k) = 0 := by
      simpa only [not_exists, not_not] using hex
    simp only [hz, mul_zero, Finset.sum_const_zero, norm_zero]
    exact hB

/-- The standard Lévy–Ciesielski amplitude at level m, including its factor1/2. -/
def schauderAmplitude (m : ℕ) : ℝ := (1 / 2) * (1 / Real.sqrt 2) ^ m

theorem schauderAmplitude_nonneg (m : ℕ) : 0 ≤ schauderAmplitude m := by
  unfold schauderAmplitude
  positivity

/-- The actual level-m random continuous function on the Gaussian sample. -/
def gaussianSchauderLevel (m : ℕ) (t : ℝ) (ω : GaussianSequenceSample) : ℝ :=
  schauderAmplitude m * ∑ k : Fin (2 ^ m),
    gaussianCoordinate (dyadicGaussianIndex m k) ω * schauderHat ((2 : ℝ) ^ m * t - k)

theorem continuous_gaussianSchauderLevel (m : ℕ) (ω : GaussianSequenceSample) :
    Continuous (fun t => gaussianSchauderLevel m t ω) := by
  unfold gaussianSchauderLevel
  apply Continuous.const_mul
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul
    (continuous_schauderHat.comp (by fun_prop)))

theorem measurable_gaussianSchauderLevel (m : ℕ) (t : ℝ) :
    Measurable (gaussianSchauderLevel m t) := by
  unfold gaussianSchauderLevel
  apply Measurable.const_mul
  exact Finset.measurable_sum _ (fun k _ => (measurable_gaussianCoordinate _).mul measurable_const)

/-- The deterministic uniform bound produced by the proved coefficient event. -/
theorem norm_gaussianSchauderLevel_le (m : ℕ) (ω : GaussianSequenceSample)
    (hb : ∀ k : Fin (2 ^ m), |gaussianCoordinate (dyadicGaussianIndex m k) ω| < (m : ℝ))
    (t : ℝ) : ‖gaussianSchauderLevel m t ω‖ ≤ (m : ℝ) * schauderAmplitude m := by
  unfold gaussianSchauderLevel
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (schauderAmplitude_nonneg m)]
  calc
    _ ≤ schauderAmplitude m * (m : ℝ) := mul_le_mul_of_nonneg_left
      (norm_sum_schauderHat_le _ _ (m : ℝ) (Nat.cast_nonneg m)
        (fun k => (hb k).le)) (schauderAmplitude_nonneg m)
    _ = _ := mul_comm _ _

/-- The actual level bounds are summable. -/
theorem summable_schauderLevel_majorant : Summable (fun m : ℕ => (m : ℝ) * schauderAmplitude m) := by
  have hsqrt : 1 < Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hratio : ‖(1 / Real.sqrt 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity : 0 < Real.sqrt 2)).mpr hsqrt
  have h := summable_pow_mul_geometric_of_norm_lt_one (k := 1) hratio
  simpa only [pow_one, schauderAmplitude, mul_left_comm] using h.mul_left (1 / 2 : ℝ)

/-- Literal Gaussian-coefficient Schauder series, with the independent linear
coefficient at coordinate zero. Its Brownian covariance is not assumed. -/
def gaussianSchauderSeries (t : ℝ) (ω : GaussianSequenceSample) : ℝ :=
  t * gaussianCoordinate 0 ω + ∑' m, gaussianSchauderLevel m t ω

/-- Actual uniform convergence of the random Schauder levels on one AE event,
proved from Gaussian tails, finite-level union bounds and Borel–Cantelli. -/
theorem gaussianSchauderSeries_uniform_convergence :
    ∀ᵐ ω ∂gaussianSequenceMeasure,
      TendstoUniformly (fun N : Finset ℕ => fun t : ℝ => ∑ m ∈ N, gaussianSchauderLevel m t ω)
        (fun t => ∑' m, gaussianSchauderLevel m t ω) atTop := by
  filter_upwards [gaussianCoefficients_eventually_bounded] with ω hω
  apply tendstoUniformly_tsum_of_cofinite_eventually summable_schauderLevel_majorant
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hω] with m hm
  exact norm_gaussianSchauderLevel_le m ω hm

/-- The actual Gaussian-coefficient series has continuous sample paths almost
surely. No continuous-limit witness or convergence event is supplied as input. -/
theorem gaussianSchauderSeries_continuous :
    ∀ᵐ ω ∂gaussianSequenceMeasure, Continuous (fun t => gaussianSchauderSeries t ω) := by
  filter_upwards [gaussianSchauderSeries_uniform_convergence] with ω hω
  have hc : Continuous (fun t => ∑' m, gaussianSchauderLevel m t ω) :=
    hω.continuous (Filter.Frequently.of_forall fun N => continuous_finsetSum _
      (fun m _ => continuous_gaussianSchauderLevel m ω))
  exact (continuous_id.mul continuous_const).add hc

/-- Literal finite approximations of the actual series. -/
def gaussianSchauderPartial (N : ℕ) (t : ℝ) (ω : GaussianSequenceSample) : ℝ :=
  t * gaussianCoordinate 0 ω + ∑ m ∈ Finset.range N, gaussianSchauderLevel m t ω

theorem measurable_gaussianSchauderPartial (N : ℕ) (t : ℝ) :
    Measurable (gaussianSchauderPartial N t) := by
  unfold gaussianSchauderPartial
  exact (measurable_const.mul (measurable_gaussianCoordinate 0)).add
    (Finset.measurable_sum _ (fun m _ => measurable_gaussianSchauderLevel m t))

theorem measurable_gaussianSchauderSeries (t : ℝ) : Measurable (gaussianSchauderSeries t) := by
  unfold gaussianSchauderSeries
  exact (measurable_const.mul (measurable_gaussianCoordinate 0)).add
    (Measurable.tsum (fun m => measurable_gaussianSchauderLevel m t))

/-- One actual AE event supplies convergence of every evaluation of the
literal finite approximations to the constructed series. -/
theorem gaussianSchauderPartial_tendsto_all :
    ∀ᵐ ω ∂gaussianSequenceMeasure, ∀ t : ℝ,
      Tendsto (fun N => gaussianSchauderPartial N t ω) atTop
        (𝓝 (gaussianSchauderSeries t ω)) := by
  filter_upwards [gaussianSchauderSeries_uniform_convergence] with ω hω
  intro t
  have ht := (hω.tendsto_at t).comp tendsto_finset_range
  exact tendsto_const_nhds.add ht

/-- Actual approximation convergence in probability, ready for the checked
Gaussian limit-law identification theorem. -/
theorem gaussianSchauderPartial_tendstoInMeasure (t : ℝ) :
    TendstoInMeasure gaussianSequenceMeasure (fun N => gaussianSchauderPartial N t) atTop
      (gaussianSchauderSeries t) := by
  have : IsProbabilityMeasure gaussianSequenceMeasure := gaussianSequenceMeasure_probability
  exact tendstoInMeasure_of_tendsto_ae
    (fun N => (measurable_gaussianSchauderPartial N t).aestronglyMeasurable)
    (gaussianSchauderPartial_tendsto_all.mono fun ω hω => hω t)

/-- The hats vanish outside the open unit interval. -/
theorem schauderHat_eq_zero_of_le_zero {u : ℝ} (hu : u ≤ 0) : schauderHat u = 0 := by
  by_contra hn
  exact (not_lt_of_ge hu) (schauderHat_nonzero_mem hn).1

theorem schauderHat_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : schauderHat u = 0 := by
  by_contra hn
  exact (not_lt_of_ge hu) (schauderHat_nonzero_mem hn).2

theorem gaussianSchauderLevel_zero (m : ℕ) (ω : GaussianSequenceSample) :
    gaussianSchauderLevel m 0 ω = 0 := by
  unfold gaussianSchauderLevel
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k _
  rw [schauderHat_eq_zero_of_le_zero (by simp), mul_zero]

theorem gaussianSchauderLevel_one (m : ℕ) (ω : GaussianSequenceSample) :
    gaussianSchauderLevel m 1 ω = 0 := by
  unfold gaussianSchauderLevel
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k _
  have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.succ_le_of_lt k.isLt)
  rw [schauderHat_eq_zero_of_one_le (by nlinarith), mul_zero]

theorem gaussianSchauderSeries_zero (ω : GaussianSequenceSample) :
    gaussianSchauderSeries 0 ω = 0 := by
  simp only [gaussianSchauderSeries, zero_mul, gaussianSchauderLevel_zero, tsum_zero, add_zero]

theorem gaussianSchauderSeries_one (ω : GaussianSequenceSample) :
    gaussianSchauderSeries 1 ω = gaussianCoordinate 0 ω := by
  simp only [gaussianSchauderSeries, one_mul, gaussianSchauderLevel_one, tsum_zero, add_zero]

end InterlacingDiffusions.Stochastic
