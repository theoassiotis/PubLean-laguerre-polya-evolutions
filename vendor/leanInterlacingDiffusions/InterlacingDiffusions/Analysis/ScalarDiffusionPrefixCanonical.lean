module

public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorSDE
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWallCorollaries

/-! Canonical and restriction adapters for the actual stopped scalar carrier.
A constructed global continuation cap supplies canonical equality; the original
coefficient equation is still required only through its actual exit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ}

/-- A true integral with the actual terminal characterizations and a global
continuation cap is the canonical local integral on one event for all times. -/
theorem ScalarStoppedPrefixSDE.canonical_integral {l u x : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ)) :
    ∀ᵐ ω ∂P, ∀ t, S.integral t ω =
      continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous t ω := by
  have h := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    S.noise S.noise_adapted S.noise_continuous
    S.noise S.noise_adapted S.noise_continuous C hC
    S.integral S.integral_continuous S.integral_terminal
  filter_upwards [h] with ω he t
  exact (he t (fun _ _ => rfl) t le_rfl).symm

/-- The actual stopped carrier is an existing canonical unreflected prefix
equation, retaining its exact path and auxiliary coefficient processes. -/
def ScalarStoppedPrefixSDE.toUnreflected {l u x : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ)) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (scalarInteriorExit S.path l u T) where
  path := S.path
  noise := S.noise
  drift := S.drift
  adapted := S.adapted
  continuous_path := Eventually.of_forall S.continuous_path
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_continuous.mono fun _ hd s t =>
    (hd.comp continuous_real_toNNReal).intervalIntegrable s t
  noise_prefix := S.noise_prefix
  drift_prefix := S.drift_prefix
  integral_equation := by
    filter_upwards [S.equation, S.canonical_integral C hC] with ω he hc t ht
    rw [he t ht, S.initial, ← hc t]
    ring

/-- Restrict a genuine unreflected canonical equation to any smaller cutoff.
All actual paths, drift/noise and their canonical integral are retained. -/
def UnreflectedPrefixEquation.scalarRestrict {cutoff : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff)
    (cutoff' : Ω → ℝ≥0) (hcut : ∀ᵐ ω ∂P, cutoff' ω ≤ cutoff ω) :
    UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff' where
  path := S.path
  noise := S.noise
  drift := S.drift
  adapted := S.adapted
  continuous_path := S.continuous_path
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := by
    filter_upwards [S.noise_prefix, hcut] with ω he hc t ht
    exact he t (ht.trans hc)
  drift_prefix := by
    filter_upwards [S.drift_prefix, hcut] with ω he hc t ht
    exact he t (ht.trans hc)
  integral_equation := by
    filter_upwards [S.integral_equation, hcut] with ω he hc t ht
    exact he t (ht.trans hc)

end InterlacingDiffusions.Stochastic
