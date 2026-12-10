module

public import LaguerreEvolution.Internal.VectorItoDerivatives
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! Actual finite deterministic derivative caps produced on compact state sets. -/

public section

open Set
open scoped NNReal BigOperators

namespace LaguerreGeneral.Internal

lemma compact_vector_derivative_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (K : Set (ι → ℝ)) (hK : IsCompact K) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ x ∈ K, ∀ i, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x ∈ K, ∀ i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) := by
  classical
  have hfirst (i : ι) : ∃ C : ℝ≥0, ∀ x ∈ K, ‖vectorPartial f i x‖ ≤ (C : ℝ) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (vectorPartial_continuous f hf i).continuousOn
    exact ⟨⟨|C|, abs_nonneg C⟩, fun x hx => (hC x hx).trans (le_abs_self C)⟩
  have hsecond (i j : ι) : ∃ C : ℝ≥0, ∀ x ∈ K, ‖vectorSecondPartial f i j x‖ ≤ (C : ℝ) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (vectorSecondPartial_continuous f hf i j).continuousOn
    exact ⟨⟨|C|, abs_nonneg C⟩, fun x hx => (hC x hx).trans (le_abs_self C)⟩
  choose C₁ hC₁ using hfirst
  choose C₂ hC₂ using hsecond
  refine ⟨∑ i, C₁ i, ∑ i, ∑ j, C₂ i j, ?_, ?_⟩
  · intro x hx i
    exact (hC₁ i x hx).trans (by
      exact_mod_cast Finset.single_le_sum (f := C₁) (fun j _ => by positivity) (Finset.mem_univ i))
  · intro x hx i j
    apply (hC₂ i j x hx).trans
    have hij : C₂ i j ≤ ∑ k, C₂ i k := Finset.single_le_sum (f := C₂ i) (fun k _ => by positivity) (Finset.mem_univ j)
    have hi : (∑ k, C₂ i k) ≤ ∑ l, ∑ k, C₂ l k :=
      Finset.single_le_sum (f := fun l => ∑ k, C₂ l k) (fun l _ => by positivity) (Finset.mem_univ i)
    exact_mod_cast hij.trans hi

end LaguerreGeneral.Internal
