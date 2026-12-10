module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeData
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatchRegularity
public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClockAdapters
import Mathlib.Tactic

/-! The actual lifetime prefixes imply classical compact-prefix regularity
of the patched path and local pushes strictly before first wall touch. -/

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
  {σ b : ℝ → ℝ} {M : ℝ≥0} {ξ : Ω → ℝ} {l u : Ω → C(ℝ≥0, ℝ)}

theorem ReflectedYWLifetimeSolution.regular_before_touch
    (S : ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b M ξ l u)
    (hgap : ∀ ω, l ω 0 < u ω 0) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < reflectedWallTouch l u ω →
      ContinuousOn (fun t => S.path t ω) (Iic T) ∧
      ContinuousOn (fun t => S.lowerPush t ω) (Iic T) ∧
      ContinuousOn (fun t => S.upperPush t ω) (Iic T) ∧
      MonotoneOn (fun t => S.lowerPush t ω) (Iic T) ∧
      MonotoneOn (fun t => S.upperPush t ω) (Iic T) ∧
      (∀ t, t ≤ T → l ω t ≤ S.path t ω ∧ S.path t ω ≤ u ω t) := by
  filter_upwards [ae_all_iff.mpr S.path_agreement, ae_all_iff.mpr S.lower_agreement,
    ae_all_iff.mpr S.upper_agreement,
    ae_all_iff.mpr (fun n => (S.prefix_data n).continuous_path),
    ae_all_iff.mpr (fun n => (S.prefix_data n).continuous_lower),
    ae_all_iff.mpr (fun n => (S.prefix_data n).continuous_upper),
    ae_all_iff.mpr (fun n => (S.prefix_data n).lower_bound),
    ae_all_iff.mpr (fun n => (S.prefix_data n).upper_bound)]
      with ω hp hL hU hc hcL hcU hbL hbU T hT
  obtain ⟨n, hn⟩ := ywLifetimeClock_covers_before_touch l u M ω (hgap ω) T hT
  have heqp : EqOn (fun t => (S.prefix_data n).path t ω) (fun t => S.path t ω) (Iic T) :=
    fun t ht => hp n t (ht.trans hn)
  have heqL : EqOn (fun t => (S.prefix_data n).lowerPush ω t) (fun t => S.lowerPush t ω) (Iic T) :=
    fun t ht => hL n t (ht.trans hn)
  have heqU : EqOn (fun t => (S.prefix_data n).upperPush ω t) (fun t => S.upperPush t ω) (Iic T) :=
    fun t ht => hU n t (ht.trans hn)
  refine ⟨(hc n).continuousOn.congr heqp.symm, (hcL n).continuousOn.congr heqL.symm,
    (hcU n).continuousOn.congr heqU.symm, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    rw [← heqL hs, ← heqL ht]
    exact (S.prefix_data n).lowerPush ω |>.mono hst
  · intro s hs t ht hst
    rw [← heqU hs, ← heqU ht]
    exact (S.prefix_data n).upperPush ω |>.mono hst
  · intro t ht
    rw [← hp n t (ht.trans hn)]
    exact ⟨hbL n t (ht.trans hn), hbU n t (ht.trans hn)⟩

theorem ReflectedYWLifetimeSolution.finite_variation_before_touch
    (S : ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b M ξ l u)
    (hgap : ∀ ω, l ω 0 < u ω 0) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < reflectedWallTouch l u ω →
      BoundedVariationOn (fun t => S.lowerPush t ω) (Iic T) ∧
      BoundedVariationOn (fun t => S.upperPush t ω) (Iic T) := by
  filter_upwards [S.regular_before_touch hgap] with ω hω T hT
  have h := hω T hT
  exact ⟨boundedVariationOn_Iic_of_monotoneOn _ T h.2.2.2.1,
    boundedVariationOn_Iic_of_monotoneOn _ T h.2.2.2.2.1⟩

end InterlacingDiffusions.Stochastic
