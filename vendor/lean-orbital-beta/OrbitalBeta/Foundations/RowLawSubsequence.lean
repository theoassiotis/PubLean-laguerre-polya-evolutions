module

public import OrbitalBeta.Foundations.CoherentExtension
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A common subsequence for all fixed-rank probability row laws. Compact
products enforce one source index sequence, rather than separate subsequences
whose adjacent backward equations could not be compared. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

theorem exists_rowMarginals_subsequence (μs : ℕ → RowMarginals)
    (ht : ∀ k, IsTightMeasureSet (Set.range (fun n => (μs n k : Measure (Row (k+1)))))) :
    ∃ μ : RowMarginals, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, Tendsto (fun n => μs (φ n) k) atTop (𝓝 (μ k)) := by
  have hc (k : ℕ) : IsCompact (closure (Set.range (fun n => μs n k))) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht k using 1
    ext ν
    constructor
    · rintro ⟨ρ,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨μs n k,⟨n,rfl⟩,rfl⟩
  have hp : IsCompact (Set.pi Set.univ (fun k => closure (Set.range (fun n => μs n k)))) :=
    by simpa only [Set.pi, Set.mem_univ, forall_const] using
      isCompact_pi_infinite (fun k => hc k)
  have hmem (n : ℕ) : μs n ∈ Set.pi Set.univ (fun k => closure (Set.range (fun n => μs n k))) := by
    intro k _
    exact subset_closure (Set.mem_range_self n)
  obtain ⟨μ,_,φ,hφ,hlim⟩ := hp.tendsto_subseq hmem
  exact ⟨μ,φ,hφ,fun k => (continuous_apply k).tendsto μ |>.comp hlim⟩

end OrbitalBeta.Foundations
