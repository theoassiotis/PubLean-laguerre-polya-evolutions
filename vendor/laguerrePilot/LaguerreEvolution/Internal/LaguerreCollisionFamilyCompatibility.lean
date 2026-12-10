module

public import LaguerreEvolution.Internal.LaguerreCollisionCutoffFamily
public import LaguerreEvolution.Internal.LaguerreStoppedGoodPrefix
import Mathlib.Tactic

/-! The actual stopped uniqueness theorem turns the produced simultaneous
cutoff family into an eventually identical family on every finite prefix. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_collision_cutoffs_eventually_identical
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ S₀ κ : ℝ) (hS₀ : 0 ≤ S₀) (hκ : 0 < κ)
    (ξ : Ω → Fin n → ℝ)
    (hξtrace : ∀ᵐ ω ∂P, laguerreTrace n (ξ ω) = S₀)
    (hξgap : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → κ ≤ |ξ ω i-ξ ω j|)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i)
    (hX0 : ∀ k, X k 0 =ᵐ[P] ξ)
    (hXI : ∀ k i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) T ∧
      (fun ω => X k T ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreDriftRegularization n d θ
          (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hgood : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      0 < laguerreTraceGapSensor n (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k) (X k t ω)) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ K : ℕ, ∀ j, K ≤ j → ∀ k, j ≤ k →
      ∀ t ≤ (m : ℝ≥0), X j t ω = X k t ω := by
  have hcompat (j k : ℕ) : ∀ᵐ ω ∂P, j ≤ k → ∀ T t,
      X j (min t (boundedClosedExitTime
        (fun s ω => min (laguerreTraceGapSensor n (laguerreSpatialScale S₀ j) (laguerreGapScale S₀ κ j) (X j s ω))
          (laguerreTraceGapSensor n (laguerreSpatialScale S₀ j) (laguerreGapScale S₀ κ j) (X k s ω))) T ω)) ω =
      X k (min t (boundedClosedExitTime
        (fun s ω => min (laguerreTraceGapSensor n (laguerreSpatialScale S₀ j) (laguerreGapScale S₀ κ j) (X j s ω))
          (laguerreTraceGapSensor n (laguerreSpatialScale S₀ j) (laguerreGapScale S₀ κ j) (X k s ω))) T ω)) ω := by
    by_cases hjk : j ≤ k
    · have hj : 0 < laguerreGapScale S₀ κ j := laguerreGapScale_pos S₀ κ j
      have hk : 0 < laguerreGapScale S₀ κ k := laguerreGapScale_pos S₀ κ k
      have hδj : laguerreGapScale S₀ κ j/2 ≤ laguerreGapScale S₀ κ j := by linarith only [hj]
      have hδk : laguerreGapScale S₀ κ k/2 ≤ laguerreGapScale S₀ κ j :=
        (show laguerreGapScale S₀ κ k/2 ≤ laguerreGapScale S₀ κ k by linarith only [hk]).trans
          (laguerreGapScale_antitone S₀ κ hjk)
      have hh := laguerre_cutoff_common_trace_gap_exit_pathwise_unique n B hB ℱ hBa hind
        d θ (laguerreSpatialScale S₀ j) (laguerreSpatialScale S₀ k)
        (laguerreGapScale S₀ κ j/2) (laguerreGapScale S₀ κ k/2) (laguerreGapScale S₀ κ j)
        (laguerreSpatialScale_pos S₀ hS₀ j).le (laguerreSpatialScale_monotone S₀ hS₀ hjk)
        (half_pos hj) (half_pos hk) hδj hδk (X j) (X k) (hXa j) (hXa k) (hXc j) (hXc k)
        (hX j) (hX k) (hXI j) (hXI k) ((hX0 j).trans (hX0 k).symm)
        (by
          filter_upwards [hX0 j,hξgap] with ω hz hg i l hil
          rw [hz]
          exact (laguerreGapScale_le_initial_gap S₀ κ hS₀ hκ j).trans (hg i l hil))
        (by
          filter_upwards [hX0 j,hξtrace] with ω hz ht
          rw [hz,ht]
          exact (laguerreSpatialScale_initial_lt S₀ hS₀ j).le)
      exact hh.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hjk h)
  have hcompall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hcompat j k
  filter_upwards [hgood,hcompall,ae_all_iff.mpr hXc] with ω hg hc hx
  intro m
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hg m)
  refine ⟨K,?_⟩
  intro j hj k hjk t ht
  apply laguerre_cutoff_eq_on_good_prefix_of_common_exit n (laguerreSpatialScale S₀ j)
    (laguerreGapScale S₀ κ j) (fun s => X j s ω) (fun s => X k s ω) (hx j) (hx k) (m : ℝ≥0)
    (fun s hs => (laguerreTraceGapSensor_pos_iff n _ _ _).mp (hK j hj s hs)) _ t ht
  intro s
  simpa only [boundedClosedExitTime] using hc j k hjk (m : ℝ≥0) s

end LaguerreGeneral.Internal
