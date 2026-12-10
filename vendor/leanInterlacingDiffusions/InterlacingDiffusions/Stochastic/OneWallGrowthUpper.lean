module

public import InterlacingDiffusions.Stochastic.OneWallGrowthPrefix
import Mathlib.Tactic

/-! The upper-wall counterpart of the actual prefix linear-growth estimate.
The proof negates actual reflection data and actual predictable Itô classes;
it assumes no transformed integral law or moment estimate. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Reflection

/-- Negation swaps the actual increasing pushes and both contact conditions. -/
def TwoWallSolution.negate {z l u : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l u) :
    TwoWallSolution (-z) (-u) (-l) where
  path := -S.path
  lowerPush := S.upperPush
  upperPush := S.lowerPush
  continuous_lower := S.continuous_upper
  continuous_upper := S.continuous_lower
  lower_zero := S.upper_zero
  upper_zero := S.lower_zero
  decomposition := fun t => by
    simp only [ContinuousMap.neg_apply]
    have h := S.decomposition t
    linarith only [h]
  lower_bound := fun t => neg_le_neg (S.upper_bound t)
  upper_bound := fun t => neg_le_neg (S.lower_bound t)
  lower_contact := by simpa only [ContinuousMap.neg_apply, neg_lt_neg_iff] using S.upper_contact
  upper_contact := by simpa only [ContinuousMap.neg_apply, neg_lt_neg_iff] using S.lower_contact

end InterlacingDiffusions.Reflection
namespace InterlacingDiffusions.Stochastic

/-- The actual upper-wall constructor prefix obeys the same uniform envelope
bound as the lower-wall prefix, with the same linear-growth constants. -/
theorem one_upper_wall_globalData_prefix_uniform_L2_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (D : Ω → Reflection.GlobalData) (R : ℝ)
    (hlower : ∀ ω, (D ω).lower = ContinuousMap.const ℝ≥0 (-R))
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖additiveReflectedPath D t ω‖ ≤ (K : ℝ))
    (I : ℝ≥0 → Ω → ℝ) (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω)) (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, ξ ω ≤ (D ω).upper 0 ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(D ω).upper t| ≤ (A : ℝ)) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T, ‖additiveReflectedPath D t ω‖ ≤ U ω) ∧
      (∫ ω, (U ω)^2 ∂P) ≤ 2 * (A : ℝ)^2 + k *
        ((T : ℝ) + T * ((2 * (A : ℝ)^2 + k * T) * Real.exp (k * T))) := by
  let X := additiveReflectedPath D
  let Xn := fun t ω => -X t ω
  let In := fun t ω => -I t ω
  let bn := fun x => -b (-x)
  let σn := fun x => -σ (-x)
  have hnupper (ω) : -(D ω).lower = ContinuousMap.const ℝ≥0 R := by
    ext t
    simp [hlower ω]
  let S := fun ω => ((Reflection.globalSolution (D ω)).negate).reindexUpper (hnupper ω)
  have hXn : ∀ t ω, Xn t ω = (S ω).path t := by
    intro t ω
    simp only [S, Reflection.TwoWallSolution.reindexUpper_path]
    rfl
  have hbn : Continuous bn := (hb.comp continuous_neg).neg
  have hσn : Continuous σn := (hσ.comp continuous_neg).neg
  have hbng : ∀ x, ‖bn x‖ ≤ (Cb : ℝ) * (1 + |x|) := by
    intro x
    simpa only [bn, norm_neg, abs_neg] using hbg (-x)
  have hσng : ∀ x, ‖σn x‖ ≤ (Cσ : ℝ) * (1 + |x|) := by
    intro x
    simpa only [σn, norm_neg, abs_neg] using hσg (-x)
  have hXna : StronglyAdapted ℱ Xn := fun t => (hXa t).neg
  have hXnc : ∀ᵐ ω ∂P, Continuous (fun t => Xn t ω) :=
    Eventually.of_forall fun ω => ((additiveReflectedPath_geometry D).1 ω).neg
  have hXnb : ∀ᵐ ω ∂P, ∀ t, ‖Xn t ω‖ ≤ (K : ℝ) := by
    filter_upwards [hXb] with ω hω t
    simpa only [Xn, X, norm_neg] using hω t
  have hHn : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σn (Xn s ω)) t ∧
      In t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H := by
    intro t ht
    obtain ⟨H, hw, hi⟩ := hH t ht
    refine ⟨-H, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_neg H.val, hw] with z hz hwz
      change (-H.val) z = _
      rw [hz, Pi.neg_apply, hwz]
      simp [horizonIntegrand, σn, Xn, X, Set.indicator_neg]
    · rw [map_neg]
      filter_upwards [hi, Lp.coeFn_neg (itoTerminalIsometry hB ℱ hBa hind H)] with ω hiω hn
      change -I t ω = _
      rw [hn, Pi.neg_apply, hiω]
  have hZn : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (-(D ω).input) t = -ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), bn (Xn r.toNNReal ω)) + In t ω := by
    filter_upwards [hZ] with ω hω t ht
    simp only [ContinuousMap.neg_apply, bn, Xn, X, neg_neg, In, integral_neg]
    rw [hω t ht]
    ring
  have hcapn : ∀ᵐ ω ∂P, (-(D ω).upper) 0 ≤ -ξ ω ∧ |-ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(-(D ω).upper) t| ≤ (A : ℝ) := by
    filter_upwards [hcap] with ω hω
    simpa only [ContinuousMap.neg_apply, abs_neg, neg_le_neg_iff] using hω
  obtain ⟨U, hU2, hUp, hUe⟩ := one_wall_bounded_prefix_uniform_L2_envelope
    hB ℱ hBa hind bn σn Cb Cσ K A hbn hσn hbng hσng (fun ω => -ξ ω)
    (fun ω => -(D ω).input) (fun ω => -(D ω).upper) R S Xn In hXn hXna hXnc hXnb
    hIm.neg (fun t => (hI2 t).neg) (hIc.mono fun _ h => h.neg) T hHn hZn hAR hcapn
  refine ⟨U, hU2, ?_, hUe⟩
  filter_upwards [hUp] with ω hω
  simpa only [Xn, X, norm_neg] using hω

/-- The upper-wall counterpart of the explicit artificial-wall exit tail. -/
theorem one_upper_wall_globalData_prefix_exit_probability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (D : Ω → Reflection.GlobalData) (R : ℝ)
    (hlower : ∀ ω, (D ω).lower = ContinuousMap.const ℝ≥0 (-R))
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖additiveReflectedPath D t ω‖ ≤ (K : ℝ))
    (I : ℝ≥0 → Ω → ℝ) (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω)) (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, ξ ω ≤ (D ω).upper 0 ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(D ω).upper t| ≤ (A : ℝ))
    (r : ℝ) (hr : 0 < r) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    P {ω | ∃ t ≤ T, r ≤ ‖additiveReflectedPath D t ω‖} ≤
      ENNReal.ofReal ((2 * (A : ℝ)^2 + k *
        ((T : ℝ) + T * ((2 * (A : ℝ)^2 + k * T) * Real.exp (k * T)))) / r^2) := by
  obtain ⟨U, hU2, hUp, hUe⟩ := one_upper_wall_globalData_prefix_uniform_L2_envelope
    hB ℱ hBa hind b σ Cb Cσ K A hb hσ hbg hσg ξ D R hlower hXa hXb I
    hIm hI2 hIc T hH hZ hAR hcap
  exact prefix_exit_probability_le_of_uniform_L2_envelope (additiveReflectedPath D) T U
    hU2 (hUp.mono fun _ h => h.2) _ hUe r hr

end InterlacingDiffusions.Stochastic
