module

public import InterlacingDiffusions.Reflection.FiniteVariation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Pathwise mesh estimates for actual bounded-variation paths.
Reuse: Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679,
`eVariationOn.sum_le_of_monotoneOn_Iic` and compact uniform continuity.
No probabilistic quadratic-variation or stochastic Itô theorem is asserted. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Reflection

def realVariation (f : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  (eVariationOn f (Icc 0 T)).toReal

theorem sum_abs_increment_le_variation {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 T)) {u : ℕ → ℝ≥0} {n : ℕ}
    (hu : MonotoneOn u (Iic n)) (hmem : ∀ i ≤ n, u i ∈ Icc 0 T) :
    (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|) ≤ realVariation f T := by
  have h := ENNReal.toReal_mono hf (eVariationOn.sum_le_of_monotoneOn_Iic hu hmem)
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at h
  simpa only [realVariation, edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using h

/-- Actual variation bounds every finite cross-increment sum by the largest
allowed increment of the second path. -/
theorem sum_abs_cross_increment_le {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 T)) {u : ℕ → ℝ≥0} {n : ℕ}
    (hu : MonotoneOn u (Iic n)) (hmem : ∀ i ≤ n, u i ∈ Icc 0 T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ i < n, |g (u (i + 1)) - g (u i)| ≤ ε) :
    (∑ i ∈ Finset.range n, |(f (u (i + 1)) - f (u i)) *
      (g (u (i + 1)) - g (u i))|) ≤ ε * realVariation f T := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| * ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg i (Finset.mem_range.mp hi)) (abs_nonneg _)
    _ = ε * ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_increment_le_variation hf hu hmem) hε

/-- Uniform mesh; the zero mesh has an empty increment sum. -/
def uniformTime (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := T / (n : ℝ≥0) * (i : ℝ≥0)

theorem monotone_uniformTime (T : ℝ≥0) (n : ℕ) : Monotone (uniformTime T n) := by
  intro i j hij
  dsimp [uniformTime]
  gcongr

theorem uniformTime_mem (T : ℝ≥0) {n i : ℕ} (hi : i ≤ n) :
    uniformTime T n i ∈ Icc 0 T := by
  refine ⟨zero_le, ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [uniformTime]
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  calc
    uniformTime T n i ≤ uniformTime T n n := monotone_uniformTime T n hi
    _ = T := by simp [uniformTime, div_mul_cancel₀ _ hn']

theorem uniformTime_dist (T : ℝ≥0) (n i : ℕ) :
    dist (uniformTime T n (i + 1)) (uniformTime T n i) = (T : ℝ) / n := by
  rw [NNReal.dist_eq]
  have h : ((uniformTime T n (i + 1) : ℝ≥0) : ℝ) - uniformTime T n i = (T : ℝ) / n := by
    dsimp [uniformTime]
    push_cast
    ring
  rw [h, abs_of_nonneg (div_nonneg T.coe_nonneg (Nat.cast_nonneg n))]

def uniformCrossSum (f g : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    |(f (uniformTime T n (i + 1)) - f (uniformTime T n i)) *
      (g (uniformTime T n (i + 1)) - g (uniformTime T n i))|

@[simp] theorem uniformCrossSum_zero (f g : ℝ≥0 → ℝ) (T : ℝ≥0) :
    uniformCrossSum f g T 0 = 0 := by simp [uniformCrossSum]

/-- A bounded-variation path has vanishing absolute mesh cross increments
against every continuous path on the compact prefix. -/
theorem tendsto_uniformCrossSum_zero {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (uniformCrossSum f g T) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η : ℝ := ε / (realVariation f T + 1)
  have hV : 0 ≤ realVariation f T := ENNReal.toReal_nonneg
  have hη : 0 < η := div_pos hε (by linarith)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  have hsmall : ∀ᶠ n : ℕ in atTop, (T : ℝ) / n < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N, ?_⟩
  intro n hn
  have hinc : ∀ i < n, |g (uniformTime T n (i + 1)) - g (uniformTime T n i)| ≤ η := by
    intro i hi
    have h := hcontrol (uniformTime T n (i + 1)) (uniformTime_mem T (by omega))
      (uniformTime T n i) (uniformTime_mem T hi.le) (by rw [uniformTime_dist]; exact hN n hn)
    simpa only [Real.dist_eq] using h.le
  have hbound := sum_abs_cross_increment_le hf ((monotone_uniformTime T n).monotoneOn (Iic n))
    (fun i hi => uniformTime_mem T hi) hη.le hinc
  have hnonneg : 0 ≤ uniformCrossSum f g T n := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  apply lt_of_le_of_lt hbound
  have hid : η * (realVariation f T + 1) = ε := by
    dsimp [η]
    exact div_mul_cancel₀ _ (by linarith)
  nlinarith

def uniformSquareSum (f : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (f (uniformTime T n (i + 1)) - f (uniformTime T n i)) ^ 2

theorem uniformSquareSum_eq_cross (f : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) :
    uniformSquareSum f T n = uniformCrossSum f f T n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_two, abs_of_nonneg (sq_nonneg _)]

/-- Continuous finite variation has vanishing sums of squared increments along
the actual uniform partitions, including the harmless zero-mesh convention. -/
theorem tendsto_uniformSquareSum_zero {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 T)) (hc : ContinuousOn f (Icc 0 T)) :
    Tendsto (uniformSquareSum f T) atTop (𝓝 0) := by
  have heq : uniformSquareSum f T = uniformCrossSum f f T :=
    funext (uniformSquareSum_eq_cross f T)
  rw [heq]
  exact tendsto_uniformCrossSum_zero hf hc

theorem TwoWallSolution.net_uniformCrossSum_zero {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (uniformCrossSum S.net g T) atTop (𝓝 0) :=
  tendsto_uniformCrossSum_zero (S.net_boundedVariationOn T) hg

theorem TwoWallSolution.net_uniformSquareSum_zero {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : ℝ≥0) :
    Tendsto (uniformSquareSum S.net T) atTop (𝓝 0) :=
  tendsto_uniformSquareSum_zero (S.net_boundedVariationOn T)
    (S.continuous_lower.sub S.continuous_upper).continuousOn

end InterlacingDiffusions.Reflection
