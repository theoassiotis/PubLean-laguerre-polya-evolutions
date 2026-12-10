module

public import LaguerreEvolution.Internal.ScalarHalfLineInvariance
import Mathlib.Tactic

/-! Actual original-driver SDE reflection and the upper endpoint bound.
The reflected noise uses the negative of the SAME original integral class. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma scalar_sde_const_sub_residual {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (γ : ℝ)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H) :
    ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => -K t ω) S ∧
        (fun ω => (γ - X S ω) - (γ - X 0 ω) - ∫ r in Ioc (0 : ℝ) (S : ℝ), -a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H := by
  intro S
  obtain ⟨H, hH, hI⟩ := hXI S
  refine ⟨-H, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_neg H.val, hH] with z hz hHz
    change (-H.val) z = _
    rw [hz, Pi.neg_apply, hHz]
    simp only [horizonIntegrand, Set.indicator_neg]
  · rw [map_neg]
    filter_upwards [hI, Lp.coeFn_neg (itoTerminalIsometry hB ℱ hBa hind H)] with ω hi hn
    rw [integral_neg, hn]
    simp only [Pi.neg_apply]
    linarith only [hi]

set_option backward.isDefEq.respectTransparency false in
lemma scalar_ito_le_one_of_inward_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω ≤ 1)
    (hinward : ∀ᵐ ω ∂P, ∀ t, 1 ≤ X t ω → a t ω ≤ 0)
    (hzero : ∀ᵐ ω ∂P, ∀ t, 1 ≤ X t ω → K t ω = 0) :
    ∀ᵐ ω ∂P, ∀ T, X T ω ≤ 1 := by
  have hrec := scalar_sde_const_sub_residual hB.toIsPreBrownianReal ℱ hBa hind X a K 1 hXI
  have hn : ∀ᵐ ω ∂P, ∀ T, 0 ≤ 1 - X T ω := by
    apply scalar_ito_nonnegative_of_inward_drift hB ℱ hBa hind
      (fun t ω => 1 - X t ω) (fun t ω => -a t ω) (fun t ω => -K t ω)
      (fun t => stronglyMeasurable_const.sub (hXa t))
      (hXc.mono fun _ h => continuous_const.sub h)
      (ha.mono fun _ h s t => (h s t).neg) (fun t => (hKa t).neg)
      (hKc.mono fun _ h => h.neg) C
      (hKb.mono fun _ h t => by simpa only [norm_neg] using h t) hrec
    · filter_upwards [hX0] with ω hω
      linarith only [hω]
    · filter_upwards [hinward] with ω hω t ht
      have hx : 1 ≤ X t ω := by linarith only [ht]
      exact neg_nonneg.mpr (hω t hx)
    · filter_upwards [hzero] with ω hω t ht
      have hx : 1 ≤ X t ω := by linarith only [ht]
      rw [hω t hx, neg_zero]
  filter_upwards [hn] with ω hω T
  have h := hω T
  linarith only [h]

end LaguerreGeneral.Internal
