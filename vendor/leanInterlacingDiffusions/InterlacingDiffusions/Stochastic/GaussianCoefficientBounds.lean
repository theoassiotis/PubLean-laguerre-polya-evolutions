module

public import InterlacingDiffusions.Stochastic.CountableGaussianSupply
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Actual Gaussian coefficient bounds for dyadic Schauder series.
These estimates concern the constructed countable Gaussian probability, not an
assumed Brownian process or an assumed uniform-convergence event. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

/-- The actual standard Gaussian coefficient has its normalized sub-Gaussian
MGF, derived from the exact scalar Gaussian MGF. -/
theorem gaussianCoordinate_hasSubgaussianMGF (n : ℕ) :
    HasSubgaussianMGF (gaussianCoordinate n) 1 gaussianSequenceMeasure := by
  have hG : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    constructor
    · intro t
      exact integrable_exp_mul_gaussianReal t
    · intro t
      rw [mgf_id_gaussianReal]
      simp
  have hm : HasSubgaussianMGF (id : ℝ → ℝ) 1
      (gaussianSequenceMeasure.map (gaussianCoordinate n)) := by
    rw [(gaussianCoordinate_hasLaw n).map_eq]
    exact hG
  exact hm.of_map (gaussianCoordinate_hasLaw n).aemeasurable

/-- Two-sided standard Gaussian tail bound on the actual countable sample. -/
theorem gaussianCoordinate_abs_tail (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    gaussianSequenceMeasure.real {ω | u ≤ |gaussianCoordinate n ω|} ≤
      2 * Real.exp (-u ^ 2 / 2) := by
  have hp := (gaussianCoordinate_hasSubgaussianMGF n).measure_ge_le hu
  have hn := (gaussianCoordinate_hasSubgaussianMGF n).neg.measure_ge_le hu
  have heq : {ω | u ≤ |gaussianCoordinate n ω|} =
      {ω | u ≤ gaussianCoordinate n ω} ∪ {ω | u ≤ -gaussianCoordinate n ω} := by
    ext ω
    simp only [mem_union, mem_ofPred_eq, le_abs]
  rw [heq]
  have h := measureReal_union_le (μ := gaussianSequenceMeasure)
    {ω | u ≤ gaussianCoordinate n ω} {ω | u ≤ -gaussianCoordinate n ω}
  simp only [NNReal.coe_one, mul_one, Pi.neg_apply] at hp hn
  linarith

/-- The actual Gaussian coordinate used by dyadic level m and position k.
Coordinate zero remains available for the independent linear term. -/
def dyadicGaussianIndex (m k : ℕ) : ℕ := 2 ^ m + k

/-- Actual bad event that some coefficient in dyadic level m has size at
least m. This event will be proved to occur only finitely often. -/
def gaussianLevelLarge (m : ℕ) : Set GaussianSequenceSample :=
  {ω | ∃ k : Fin (2 ^ m), (m : ℝ) ≤ |gaussianCoordinate (dyadicGaussianIndex m k) ω|}

theorem measurableSet_gaussianLevelLarge (m : ℕ) : MeasurableSet (gaussianLevelLarge m) := by
  unfold gaussianLevelLarge
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion (fun k => measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_gaussianCoordinate _)))

/-- A genuine finite union bound over all 2^m actual coefficients. -/
theorem gaussianLevelLarge_measureReal_le (m : ℕ) :
    gaussianSequenceMeasure.real (gaussianLevelLarge m) ≤
      (2 : ℝ) ^ m * 2 * Real.exp (-(m : ℝ) ^ 2 / 2) := by
  have heq : gaussianLevelLarge m = ⋃ k : Fin (2 ^ m),
      {ω | (m : ℝ) ≤ |gaussianCoordinate (dyadicGaussianIndex m k) ω|} := by
    ext ω
    simp only [gaussianLevelLarge, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  calc
    _ ≤ ∑ k : Fin (2 ^ m), gaussianSequenceMeasure.real
        {ω | (m : ℝ) ≤ |gaussianCoordinate (dyadicGaussianIndex m k) ω|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin (2 ^ m), 2 * Real.exp (-(m : ℝ) ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro k _
      exact gaussianCoordinate_abs_tail _ (Nat.cast_nonneg m)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The explicit dyadic Gaussian union bound is summable, by comparison with
2 exp(-m) for every m≥4. -/
theorem summable_gaussianLevel_bound :
    Summable (fun m : ℕ => (2 : ℝ) ^ m * 2 * Real.exp (-(m : ℝ) ^ 2 / 2)) := by
  apply (Real.summable_exp_neg_nat.mul_left 2).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) htwo m
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hsquare : -(m : ℝ) ^ 2 / 2 ≤ -2 * (m : ℝ) := by nlinarith
  have hprod : (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ 2 / 2) ≤
      Real.exp (m : ℝ) * Real.exp (-2 * (m : ℝ)) :=
    mul_le_mul hpow (Real.exp_le_exp.mpr hsquare) (by positivity) (by positivity)
  calc
    _ = 2 * ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp (m : ℝ) * Real.exp (-2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The actual probabilities of the bad dyadic coefficient levels have finite
sum; this is the substantive input to the first Borel–Cantelli lemma. -/
theorem gaussianLevelLarge_tsum_ne_top :
    (∑' m, gaussianSequenceMeasure (gaussianLevelLarge m)) ≠ ∞ := by
  have hs : Summable (fun m => gaussianSequenceMeasure.real (gaussianLevelLarge m)) :=
    summable_gaussianLevel_bound.of_nonneg_of_le (fun _ => measureReal_nonneg)
      gaussianLevelLarge_measureReal_le
  have h := hs.tsum_ofReal_ne_top
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- Actual almost-sure simultaneous control of all coefficients in every
sufficiently late dyadic level. No coefficient-growth event is assumed. -/
theorem gaussianCoefficients_eventually_bounded :
    ∀ᵐ ω ∂gaussianSequenceMeasure, ∀ᶠ m in atTop, ∀ k : Fin (2 ^ m),
      |gaussianCoordinate (dyadicGaussianIndex m k) ω| < (m : ℝ) := by
  have h := ae_eventually_notMem gaussianLevelLarge_tsum_ne_top
  simpa only [gaussianLevelLarge, mem_ofPred_eq, not_exists, not_le] using h

end InterlacingDiffusions.Stochastic
