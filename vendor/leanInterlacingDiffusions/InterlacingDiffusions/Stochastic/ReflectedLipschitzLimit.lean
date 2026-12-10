module

public import LaguerreEvolution.Internal.PicardContinuousLimit
import Mathlib.Tactic

/-! An actual original-filtration continuous limit from geometric L²
supremum increment dominators. This is a generic convergence adapter for the
reflected Picard construction, not a fixed-point or limit-equation theorem. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual geometric L² prefix dominators imply eventual summable pathwise
increment bounds on a single common event. -/
lemma reflected_picard_eventually_small_increments
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (U : ℕ → Ω → ℝ)
    (hU2 : ∀ n, MemLp (U n) 2 P)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X (n+1) t ω - X n t ω‖ ≤ U n ω)
    (A : ℝ) (hA : 0 ≤ A)
    (hUenergy : ∀ n, (∫ ω, (U n ω)^2 ∂P) ≤ A * (1/4 : ℝ)^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ T,
      ‖X (n+2) t ω - X (n+1) t ω‖ ≤ 2 * (3/4 : ℝ)^n := by
  have hsmall := ae_eventually_norm_small_of_geometric_energy U hU2 A hA hUenergy
  filter_upwards [hsmall, ae_all_iff.mpr hdom] with ω hs hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn t ht => ?_⟩
  have hnext := hN (n+1) (hn.trans (Nat.le_succ n))
  have hdom' := hd (n+1) t ht
  have hu : U (n+1) ω ≤ ‖U (n+1) ω‖ := le_abs_self _
  have hp : (3/4 : ℝ)^(n+1) ≤ 2 * (3/4 : ℝ)^n := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) n]
  exact (hdom'.trans hu).trans (hnext.le.trans hp)

/-- Construct the literal upstream limit from actual geometric L² prefix
increment dominators, with original-filtration adaptation and quantitative
mean-square convergence. -/
lemma reflected_picard_continuous_limit_of_L2_dominators
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℕ → ℝ≥0 → Ω → ℝ)
    (ha : ∀ n, StronglyAdapted ℱ (X n))
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (h2 : ∀ n t, MemLp (X n t) 2 P)
    (T : ℝ≥0) (U : ℕ → Ω → ℝ) (hU2 : ∀ n, MemLp (U n) 2 P)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X (n+1) t ω - X n t ω‖ ≤ U n ω)
    (A : ℝ) (hA : 0 ≤ A)
    (hUenergy : ∀ n, (∫ ω, (U n ω)^2 ∂P) ≤ A * (1/4 : ℝ)^n) :
    StronglyAdapted ℱ (picardContinuousLimit X T) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => picardContinuousLimit X T t ω) ∧
        ∀ t, Tendsto (fun n => X n (min t T) ω) atTop (𝓝 (picardContinuousLimit X T t ω))) ∧
      ∀ t, MemLp (picardContinuousLimit X T t) 2 P ∧
        Tendsto (fun n => ∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω)^2 ∂P)
          atTop (𝓝 0) ∧
        ∀ n, (∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω)^2 ∂P) ≤
          4 * A * (1/4 : ℝ)^n := by
  have hinc := reflected_picard_eventually_small_increments X T U hU2 hdom A hA hUenergy
  have hpath := picardContinuousLimit_common_paths X T hc hinc
  have hgeo (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      (∫ ω, (X (n+1) t ω - X n t ω)^2 ∂P) ≤ A * (1/4 : ℝ)^n := by
    apply le_trans _ (hUenergy n)
    apply integral_mono_ae ((h2 (n+1) t).sub (h2 n t)).integrable_sq (hU2 n).integrable_sq
    filter_upwards [hdom n] with ω hω
    have hh : ‖X (n+1) t ω - X n t ω‖ ≤ ‖U n ω‖ :=
      (hω t ht).trans (le_abs_self _)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using hs
  exact ⟨picardContinuousLimit_stronglyAdapted ℱ X T ha, hpath,
    picardContinuousLimit_mean_square ℱ X T ha h2
      (hpath.mono fun _ h => h.2) A hA hgeo⟩

omit [IsProbabilityMeasure P] in
/-- Every Picard iterate has the same initial value, so its actual common
continuous limit has that value almost surely. -/
lemma reflected_picard_limit_initial
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ξ : Ω → ℝ)
    (hinit : ∀ n, X n 0 =ᵐ[P] ξ)
    (hpath : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => X n (min t T) ω) atTop
      (𝓝 (picardContinuousLimit X T t ω))) :
    picardContinuousLimit X T 0 =ᵐ[P] ξ := by
  filter_upwards [hpath, ae_all_iff.mpr hinit] with ω hp hi
  have hconst : Tendsto (fun n => X n (min 0 T) ω) atTop (𝓝 (ξ ω)) := by
    simpa only [zero_min] using
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hi n).symm) :
        Tendsto (fun n => X n 0 ω) atTop (𝓝 (ξ ω)))
  exact tendsto_nhds_unique (hp 0) hconst

end InterlacingDiffusions.Stochastic
