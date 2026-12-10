module

public import OrbitalBeta.Foundations.OmegaCompactness
public import OrbitalBeta.Foundations.WeightedTraceLimit
public import Mathlib.Topology.Sequences

/-! O-V subsequences from bounded first and second normalized row statistics.
The selected rows keep their original sizes; no reindexing into wrong chambers occurs. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

lemma rowBoundary_gamma1 (a : Draft.Array) (n : ℕ) :
    (rowBoundary a n).gamma1 = gamma1At a n := by
  exact congrArg (fun q : DeltaSpace => q.2.2.1) (rowBoundary_coordinates a n)

lemma rowBoundary_delta (a : Draft.Array) (n : ℕ) :
    (rowBoundary a n).delta = deltaAt a n := by
  exact congrArg (fun q : DeltaSpace => q.2.2.2) (rowBoundary_coordinates a n)



theorem exists_ov_subsequence_of_bounded_statistics (a : Draft.Array) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n, |gamma1At a n| ≤ C) (hd : ∀ n, deltaAt a n ≤ C^2) :
    ∃ ω : Omega, ω ∈ omegaBox C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => statisticCoordinates a (φ n)) atTop (𝓝 ω.deltaCoordinates) := by
  have hrow (n : ℕ) : rowBoundary a n ∈ omegaBox C := by
    change |(rowBoundary a n).gamma1| ≤ C ∧ (rowBoundary a n).delta ≤ C^2
    rw [rowBoundary_gamma1, rowBoundary_delta]
    exact ⟨hg n,hd n⟩
  obtain ⟨ω,hω,φ,hφ,ht⟩ := (isCompact_omegaBox hC).tendsto_subseq hrow
  refine ⟨ω,hω,φ,hφ,?_⟩
  simpa only [Function.comp_def, rowBoundary_coordinates] using
    continuous_deltaCoordinates.tendsto ω |>.comp ht

end OrbitalBeta.Foundations
