module

public import LaguerreEvolution.Internal.EventuallyConstantVectorLimit
public import LaguerreEvolution.Internal.LaguerreGapTraceSensor
public import LaguerreEvolution.Internal.LaguerreCollisionScales
import Mathlib.Tactic

/-! The actual raw vector limit of eventually constant orthant-valued prefixes.
No compact cube bound or independently supplied limit process is needed. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace LaguerreGeneral.Internal

theorem orthant_vector_global_limit_of_eventually_constant_prefixes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i)
    (ξ : Ω → Fin n → ℝ) (h0 : ∀ k, X k 0 =ᵐ[P] ξ)
    (hevent : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ K : ℕ, ∀ j, K ≤ j → ∀ k, j ≤ k →
      ∀ t ≤ (m : ℝ≥0), X j t ω = X k t ω) :
    StronglyAdapted ℱ (vectorPicardGlobalLimit X) ∧
    (vectorPicardGlobalLimit X 0 =ᵐ[P] ξ) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => vectorPicardGlobalLimit X t ω) ∧
      (∀ t i, 0 ≤ vectorPicardGlobalLimit X t ω i) ∧
      (∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (vectorPicardGlobalLimit X t ω))) ∧
      ∀ m : ℕ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ t ≤ (m : ℝ≥0),
        vectorPicardGlobalLimit X t ω = X k t ω) := by
  have hinc (m : ℕ) (i : Fin n) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
    filter_upwards [hevent] with ω he
    obtain ⟨K,hK⟩ := he m
    filter_upwards [eventually_ge_atTop K] with k hk
    intro t ht
    have h := congrFun (hK (k+1) (by omega) (k+2) (by omega) t ht) i
    rw [h,sub_self,norm_zero]
    positivity
  have hcommon := vectorPicardGlobalLimit_common_paths n X hXc hinc
  refine ⟨vectorPicardGlobalLimit_stronglyAdapted ℱ n X hXa,
    vectorPicardGlobalLimit_initial n X ξ h0 (hcommon.mono fun _ h => h.2),?_⟩
  filter_upwards [hcommon,hevent,ae_all_iff.mpr hX] with ω hc he hx
  refine ⟨hc.1,?_,hc.2,?_⟩
  · intro t i
    exact ge_of_tendsto ((continuous_apply i).tendsto _ |>.comp (hc.2 t))
      (Eventually.of_forall fun k => hx k t i)
  · intro m
    obtain ⟨K,hK⟩ := he m
    refine ⟨K,?_⟩
    intro k hk t ht
    have hconst : Tendsto (fun j => X j t ω) atTop (𝓝 (X K t ω)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with j hj
      exact hK K le_rfl j hj t ht
    exact (tendsto_nhds_unique (hc.2 t) hconst).trans (hK K le_rfl k hk t ht)

theorem orthant_vector_limit_laguerre_good_prefix
    {Ω : Type*} (n : ℕ) (S₀ κ : ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω)
    (heq : ∀ m : ℕ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ t ≤ (m : ℝ≥0), Y t ω = X k t ω)
    (hgood : ∀ m : ℕ, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      0 < laguerreTraceGapSensor n (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k) (X k t ω)) :
    ∀ m : ℕ, ∃ k : ℕ, (∀ t ≤ (m : ℝ≥0), Y t ω = X k t ω) ∧
      ∀ t ≤ (m : ℝ≥0),
        (∀ i j, i ≠ j → laguerreGapScale S₀ κ k < |Y t ω i-Y t ω j|) ∧
        laguerreTrace n (Y t ω) < laguerreSpatialScale S₀ k := by
  intro m
  obtain ⟨K,hK⟩ := heq m
  obtain ⟨k,hg,hk⟩ := ((hgood m).and (eventually_ge_atTop K)).exists
  refine ⟨k,hK k hk,?_⟩
  intro t ht
  rw [hK k hk t ht]
  exact (laguerreTraceGapSensor_pos_iff n _ _ _).mp (hg t ht)

end LaguerreGeneral.Internal
