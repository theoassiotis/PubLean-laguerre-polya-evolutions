module

public import OrbitalBeta.Boundary.OrbitalSubsequenceDiagonals
public import OrbitalBeta.Foundations.FiniteDiagonalMoments

/-! Tightness, common-source coherent subsequences and scalar marginals.
These exact consumers make no uniqueness, extremality or joint iid claim. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    ∃ M : Law, Coherent (OrbitalBeta.dixonAnderson (.finite t)) M ∧
      (∀ k, Measure.map (fun b : Draft.Array => diagonal b k) (M : Measure Draft.Array) =
        finiteDiagonalLaw t ω) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n => OrbitalBeta.orbitalPrefixAt (.finite t) a k (φ n)) atTop
          (𝓝 (OrbitalBeta.arrayPrefixLaw M k)) :=
  OrbitalBeta.exists_coherent_orbitalPrefix_subsequence_with_diagonals t hω

#print axioms orbitalBetaPrefix_map_prefixDiagonal
#print axioms covariance_prefixDiagonal_of_ne
#print axioms tendsto_covariance_prefixDiagonal_of_ovLimit
#print axioms isTightMeasureSet_rows_of_dirichletTrace_mixtures
#print axioms isCompact_interlacingPrefix_top_mem
#print axioms dirichletTraceKernel_comp_downRowKernel
#print axioms isTightMeasureSet_orbitalRowAt_of_ovLimit
#print axioms exists_rowMarginals_subsequence
#print axioms dixonAnderson_comp_eq_of_tendsto
#print axioms continuous_orbitalBetaPrefix_probabilityMeasure
#print axioms OrbitalBeta.exists_coherent_orbitalPrefix_subsequence
#print axioms OrbitalBeta.exists_coherent_orbitalPrefix_subsequence_with_diagonals

end OrbitalBeta.Audit
