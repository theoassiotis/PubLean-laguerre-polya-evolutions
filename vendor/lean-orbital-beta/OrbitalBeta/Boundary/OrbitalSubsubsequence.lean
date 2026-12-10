module

public import OrbitalBeta.Boundary.OrbitalPrefixSubsequence

/-! Every prescribed increasing sequence of source ranks has a further
common subsequence converging at every rank to one actual coherent law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- Reindex the tight row-law families by the prescribed source sequence
before taking one common compact-product subsequence. -/
theorem exists_coherent_orbitalRow_subsubsequence (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k,
        Tendsto (fun n => orbitalRowAt (.finite t) a k (φ (ψ n))) atTop
          (𝓝 (lawRowMarginals M k)) := by
  let μs : ℕ → RowMarginals := fun N k => orbitalRowAt (.finite t) a k (φ N)
  have ht (k : ℕ) : IsTightMeasureSet
      (range (fun N => (μs N k : Measure (Row (k+1))))) := by
    apply (isTightMeasureSet_orbitalRowAt_of_ovLimit t hω k).subset
    rintro μ ⟨N, rfl⟩
    exact ⟨φ N, rfl⟩
  obtain ⟨μ, ψ, hψ, hlim⟩ := exists_rowMarginals_subsequence μs ht
  have hμ : BackwardMarginals (dixonAnderson (.finite t)) μ := by
    intro k
    apply dixonAnderson_comp_eq_of_tendsto (.finite t) k (hlim (k+1)) (hlim k)
    exact ((hφ.comp hψ).tendsto_atTop.eventually
      (orbitalRowAt_adjacent_eventually (.finite t) a k)).mono (fun n hn => hn.symm)
  refine ⟨orbitalBetaExtension (.finite t) μ,
    orbitalBetaExtension_coherent (.finite t) μ hμ, ψ, hψ, ?_⟩
  rw [lawRowMarginals_orbitalBetaExtension (.finite t) μ hμ]
  exact hlim

/-- The same further source sequence works at ALL finite prefixes and has
the actual prefix marginals of ONE coherent array law as its weak limits.
No uniqueness, extremality or prescribed-parameter recovery is asserted. -/
theorem exists_coherent_orbitalPrefix_subsubsequence (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k,
        Tendsto (fun n => orbitalPrefixAt (.finite t) a k (φ (ψ n))) atTop
          (𝓝 (arrayPrefixLaw M k)) := by
  obtain ⟨M, hM, ψ, hψ, hlim⟩ := exists_coherent_orbitalRow_subsubsequence t hω φ hφ
  refine ⟨M, hM, ψ, hψ, fun k => ?_⟩
  rw [arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (.finite t) M hM k]
  exact tendsto_orbitalPrefixAt_of_row_tendsto (.finite t) a k (hlim k)

end OrbitalBeta
