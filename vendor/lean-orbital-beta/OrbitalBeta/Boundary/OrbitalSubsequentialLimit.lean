module

public import OrbitalBeta.Foundations.RowLawSubsequence
public import OrbitalBeta.Foundations.OrbitalRowTightness
public import OrbitalBeta.Foundations.FellerWeakLimits
public import OrbitalBeta.Foundations.CoherentCorrespondence

/-! O-V upper rows have one common source-index subsequence whose every row
marginal converges to an actual coherent array law. Uniqueness of that law,
its extremality and prescribed Omega recovery are separate obligations. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

theorem exists_coherent_orbitalRow_subsequence (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    ∃ M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n => orbitalRowAt (.finite t) a k (φ n)) atTop
          (𝓝 (lawRowMarginals M k)) := by
  let μs : ℕ → RowMarginals := fun N k => orbitalRowAt (.finite t) a k N
  obtain ⟨μ,φ,hφ,hlim⟩ := exists_rowMarginals_subsequence μs
    (fun k => isTightMeasureSet_orbitalRowAt_of_ovLimit t hω k)
  have hμ : BackwardMarginals (dixonAnderson (.finite t)) μ := by
    intro k
    apply dixonAnderson_comp_eq_of_tendsto (.finite t) k (hlim (k+1)) (hlim k)
    exact (hφ.tendsto_atTop.eventually (orbitalRowAt_adjacent_eventually (.finite t) a k)).mono
      (fun n hn => hn.symm)
  refine ⟨orbitalBetaExtension (.finite t) μ,
    orbitalBetaExtension_coherent (.finite t) μ hμ, φ,hφ, ?_⟩
  rw [lawRowMarginals_orbitalBetaExtension (.finite t) μ hμ]
  exact hlim

end OrbitalBeta
