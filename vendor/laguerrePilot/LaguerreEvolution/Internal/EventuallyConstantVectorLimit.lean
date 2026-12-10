module

public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
public import LaguerreEvolution.Internal.JacobiCollisionScale
import Mathlib.Tactic

/-! The actual old raw global vector limit of a family that is eventually
identical on every finite natural-time prefix. No limit object is postulated. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

theorem vector_global_limit_of_eventually_constant_prefixes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (ξ : Ω → Fin n → ℝ) (h0 : ∀ k, X k 0=ᵐ[P] ξ)
    (hevent : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ K : ℕ, ∀ j, K ≤ j → ∀ k, j ≤ k →
      ∀ t ≤ (m : ℝ≥0), X j t ω=X k t ω) :
    StronglyAdapted ℱ (vectorPicardGlobalLimit X) ∧
    (vectorPicardGlobalLimit X 0=ᵐ[P] ξ) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => vectorPicardGlobalLimit X t ω) ∧
      (∀ t, vectorPicardGlobalLimit X t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      (∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (vectorPicardGlobalLimit X t ω))) ∧
      ∀ m : ℕ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ t ≤ (m : ℝ≥0),
        vectorPicardGlobalLimit X t ω=X k t ω) := by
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
  · intro t
    exact isClosed_Icc.mem_of_tendsto (hc.2 t) (Eventually.of_forall fun k => hx k t)
  · intro m
    obtain ⟨K,hK⟩ := he m
    refine ⟨K,?_⟩
    intro k hk t ht
    have hconst : Tendsto (fun j => X j t ω) atTop (𝓝 (X K t ω)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with j hj
      exact hK K le_rfl j hj t ht
    exact (tendsto_nhds_unique (hc.2 t) hconst).trans (hK K le_rfl k hk t ht)

theorem continuous_strictMono_of_injective_paths
    (n : ℕ) (X : ℝ≥0 → Fin n → ℝ) (hc : Continuous X)
    (h0 : StrictMono (X 0)) (hinj : ∀ t, Function.Injective (X t)) :
    ∀ t, StrictMono (X t) := by
  intro t i j hij
  have hf : Continuous (fun s => X s j-X s i) :=
    ((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)
  have hpos : 0 < X 0 j-X 0 i := sub_pos.mpr (h0 hij)
  by_contra hn
  have hneg : X t j-X t i ≤ 0 := sub_nonpos.mpr (le_of_not_gt hn)
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc' (show (0 : ℝ≥0) ≤ t from bot_le)
    hf.continuousOn (show (0 : ℝ) ∈ Icc (X t j-X t i) (X 0 j-X 0 i) from ⟨hneg,hpos.le⟩)
  exact (ne_of_lt hij) ((hinj s) (sub_eq_zero.mp hzero).symm)

theorem vector_limit_coarse_good_prefix
    {Ω : Type*} (n : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω)
    (heq : ∀ m : ℕ,∃ K : ℕ,∀ k,K ≤ k → ∀ t ≤ (m : ℝ≥0),Y t ω=X k t ω)
    (hgood : ∀ m : ℕ,∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),∀ i j,i ≠ j →
      jacobiCollisionScale κ k < |X k t ω i-X k t ω j|) :
    ∀ m : ℕ,∃ k : ℕ,(∀ t ≤ (m : ℝ≥0),Y t ω=X k t ω) ∧
      ∀ t ≤ (m : ℝ≥0),∀ i j,i ≠ j → jacobiCollisionScale κ k/2 ≤ |Y t ω i-Y t ω j| := by
  intro m
  obtain ⟨K,hK⟩ := heq m
  obtain ⟨k,hg,hk⟩ := ((hgood m).and (eventually_ge_atTop K)).exists
  refine ⟨k,hK k hk,?_⟩
  intro t ht i j hij
  rw [hK k hk t ht]
  have hp := jacobiCollisionScale_pos κ hκ k
  have hh := hg t ht i j hij
  linarith only [hp,hh]

end LaguerreGeneral.Internal
