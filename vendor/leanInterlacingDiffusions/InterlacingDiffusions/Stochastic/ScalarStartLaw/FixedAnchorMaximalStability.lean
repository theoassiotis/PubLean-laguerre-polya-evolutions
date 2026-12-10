module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStability

/-! Compact-time scalar stability on a common Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- A global scalar solution with bounded noise and zero drift is a true
martingale with square-integrable deterministic-time observations. -/
theorem GlobalScalarSolution.martingale_memLp_of_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ : ℝ → ℝ} {hσc : Continuous σ} {y : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc y)
    (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) :
    Martingale Z.path ℱ P ∧ ∀ t, MemLp (Z.path t) 2 P := by
  exact (globalScalarSolution_toRandomInitial Z).martingale_memLp_of_bounded C hσb (memLp_const y)

/-- Along a subsequence of any convergent sequence of starts, the actual scalar
solutions converge uniformly on each fixed time horizon almost surely. -/
theorem globalScalarSolutions_exists_seq_uniform_of_start
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    (Z : ∀ x : ℝ, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    {xs : ℕ → ℝ} {x : ℝ} (hx : Tendsto xs atTop (𝓝 x)) (T : ℝ≥0) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ t ≤ T, dist ((Z (xs (ns n))).path t ω) ((Z x).path t ω) < ε := by
  have hMax (n : ℕ) := randomInitialScalarSolution_maximalSquareStability
    (globalScalarSolution_toRandomInitial (Z (xs n))) (globalScalarSolution_toRandomInitial (Z x))
    L C hσ hσb (memLp_const (xs n)) (memLp_const x) T
  choose V _ hV2 _ hV hVe using hMax
  simp only [integral_const, probReal_univ, one_smul] at hVe
  have hStart : Tendsto (fun n => (xs n - x)^2) atTop (𝓝 0) := by
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
      (hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))).pow 2
  have hLimit : Tendsto (fun n => ∫ ω, (V n ω)^2 ∂P) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hVe
    simpa only [mul_zero, zero_mul] using
      (hStart.const_mul 8).mul_const (Real.exp (2*(L : ℝ)^2*(T : ℝ)))
  have hProb : TendstoInMeasure P V atTop (fun _ => 0) :=
    real_tendstoInMeasure_of_mean_square_tendsto V (fun _ => 0)
      (by simpa only [sub_zero] using hV2) (by simpa only [sub_zero] using hLimit)
  obtain ⟨ns, hns, hlim⟩ := hProb.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr hV] with ω hlim hVω ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  exact (lt_of_le_of_lt (hVω (ns n) t ht) hn)

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
