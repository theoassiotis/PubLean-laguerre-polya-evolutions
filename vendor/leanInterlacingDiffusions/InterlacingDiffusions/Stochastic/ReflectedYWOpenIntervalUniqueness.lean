module

public import InterlacingDiffusions.Stochastic.ReflectedYWOpenIntervalExistence
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency
import Mathlib.Tactic

/-! Actual path and signed-net uniqueness strictly before physical exit for
finite-open-interval reflected YW solutions. Only source-local coefficients
enter this theorem; no family consistency or exhaustion is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {a c : ℝ} {η : ℝ≥0} {ξ : Ω → ℝ} {l u : Ω → C(ℝ≥0, ℝ)}

/-- Any two actual solutions driven by the same original noise, walls and
initial state have the same path and signed correction before physical exit.
No value or regularity of the individual pushes is asserted at the lifetime. -/
theorem ReflectedYWOpenIntervalSolution.path_net_unique_before_exit
    (S R : ReflectedYWOpenIntervalSolution P B hB ℱ hBa hind σ b a c η ξ l u)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hη : 0 < η) (hgap : ∀ ω, l ω 0 < u ω 0)
    (hbufL : ∀ ω, a + 2*(η : ℝ) ≤ l ω 0) (hbufU : ∀ ω, u ω 0 ≤ c - 2*(η : ℝ))
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Ioo a c, ∀ y ∈ Ioo a c, x ≠ y →
      (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < openIntervalWallLifetime l u a c ω →
      S.path t ω = R.path t ω ∧
      S.lowerPush t ω - S.upperPush t ω = R.lowerPush t ω - R.upperPush t ω := by
  have hdomain (W : ReflectedYWOpenIntervalSolution P B hB ℱ hBa hind σ b a c η ξ l u)
      (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ openIntervalWallClock l u a c η n ω →
        (W.prefix_data n).path t ω ∈ Ioo a c := by
    filter_upwards [(W.prefix_data n).lower_bound, (W.prefix_data n).upper_bound]
      with ω hL hU t ht
    have hb := openIntervalWallClock_prefix_bounds l u a c η hη hgap hbufL hbufU n ω t ht
    have hδ := openIntervalWallBuffer_pos η hη n
    exact ⟨(by linarith [hb.2.1] : a < l ω t).trans_le (hL t ht),
      (hU t ht).trans_lt (by linarith [hb.2.2] : u ω t < c)⟩
  have hcon (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ openIntervalWallClock l u a c η n ω →
      (S.prefix_data n).path t ω = (R.prefix_data n).path t ω ∧
      (S.prefix_data n).lowerPush ω t - (S.prefix_data n).upperPush ω t =
        (R.prefix_data n).lowerPush ω t - (R.prefix_data n).upperPush ω t := by
    have h0 : (S.prefix_data n).path 0 =ᵐ[P] (R.prefix_data n).path 0 := by
      filter_upwards [S.path_agreement n, R.path_agreement n] with ω hs hr
      rw [hs 0 bot_le, hr 0 bot_le, S.initial ω, R.initial ω]
    exact (S.prefix_data n).path_net_consistent (R.prefix_data n)
      (Eventually.of_forall fun _ => le_rfl)
      (openIntervalWallCutoffSensor_adapted ℱ l u hl hu a c η n)
      (Eventually.of_forall (openIntervalWallCutoffSensor_continuous l u a c η n))
      hρ K hnoise (hdomain S n) (hdomain R n) L hb h0
  filter_upwards [ae_all_iff.mpr hcon, ae_all_iff.mpr S.path_agreement,
    ae_all_iff.mpr S.lower_agreement, ae_all_iff.mpr S.upper_agreement,
    ae_all_iff.mpr R.path_agreement, ae_all_iff.mpr R.lower_agreement,
    ae_all_iff.mpr R.upper_agreement] with ω hc hSp hSL hSU hRp hRL hRU t ht
  obtain ⟨n, hn⟩ := openIntervalWallClock_covers_before l u a c η hη ω t ht
  simpa only [hSp n t hn, hSL n t hn, hSU n t hn, hRp n t hn, hRL n t hn, hRU n t hn]
    using hc n t hn

end InterlacingDiffusions.Stochastic
