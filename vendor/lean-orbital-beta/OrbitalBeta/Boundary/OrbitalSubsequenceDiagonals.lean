module

public import OrbitalBeta.Boundary.OrbitalPrefixSubsequence
public import OrbitalBeta.Foundations.FiniteDiagonalLaw

/-! Every coherent orbital subsequential limit has the prescribed scalar
diagonal marginals. Joint independence and uniqueness remain separate. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

theorem orbitalPrefixAt_map_prefixDiagonal (t : PositiveTheta) (a : Draft.Array)
    (k N : ℕ) (hk : k ≤ N) (i : Fin (k+1)) :
    Measure.map (prefixDiagonal k i)
      (orbitalPrefixAt (.finite t) a k N : Measure (OrbitalPrefix (k+1))) =
      Measure.map (weightedTrace (a N).val) (dirichletWeights (N+1) t) := by
  rw [orbitalPrefixAt_eq_comp, Measure.coe_toProbabilityMeasure,
    Measure.map_comp _ _ (measurable_prefixDiagonal k i),
    orbitalBetaPrefix_map_prefixDiagonal]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [orbitalRowAt_add, dirichletTraceKernel_comp_orbitalRowLaw]
  rfl

theorem arrayPrefixLaw_map_lastDiagonal (M : Draft.Law) (k : ℕ) :
    (arrayPrefixLaw M k).map (prefixDiagonal k (Fin.last k)) =
      (Measure.map (fun a : Draft.Array => diagonal a k) (M : Measure Draft.Array)).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (prefixDiagonal k (Fin.last k))
    (Measure.map (arrayPrefix k) (M : Measure Draft.Array)) = _
  rw [Measure.map_map (measurable_prefixDiagonal k (Fin.last k)) (measurable_arrayPrefix k)]
  congr 1
  funext a
  exact prefixDiagonal_arrayPrefix k (Fin.last k) a

theorem orbitalPrefix_limit_diagonalLaw (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (M : Draft.Law) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : ∀ k, Tendsto (fun n => orbitalPrefixAt (.finite t) a k (φ n)) atTop
      (𝓝 (arrayPrefixLaw M k))) (k : ℕ) :
    Measure.map (fun b : Draft.Array => diagonal b k) (M : Measure Draft.Array) =
      finiteDiagonalLaw t ω := by
  have hdiag := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => orbitalPrefixAt (.finite t) a k (φ n)) (arrayPrefixLaw M k) (hlim k)
    (continuous_prefixDiagonal k (Fin.last k))
  have htrace := (tendsto_weightedTraceLaw_of_ovLimit t hω).comp hφ.tendsto_atTop
  have heq : (fun n => (orbitalPrefixAt (.finite t) a k (φ n)).map (prefixDiagonal k (Fin.last k))) =ᶠ[atTop]
      (fun n => ((dirichletWeights (φ n+1) t).map (weightedTrace (a (φ n)).val)).toProbabilityMeasure) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact orbitalPrefixAt_map_prefixDiagonal t a k (φ n) hn (Fin.last k)
  have h := tendsto_nhds_unique (hdiag.congr' heq) htrace
  rw [arrayPrefixLaw_map_lastDiagonal] at h
  exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) h

theorem exists_coherent_orbitalPrefix_subsequence_with_diagonals (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    ∃ M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      (∀ k, Measure.map (fun b : Draft.Array => diagonal b k) (M : Measure Draft.Array) =
        finiteDiagonalLaw t ω) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n => orbitalPrefixAt (.finite t) a k (φ n)) atTop
          (𝓝 (arrayPrefixLaw M k)) := by
  obtain ⟨M,hM,φ,hφ,hlim⟩ := exists_coherent_orbitalPrefix_subsequence t hω
  exact ⟨M,hM,orbitalPrefix_limit_diagonalLaw t hω M hφ hlim,φ,hφ,hlim⟩

end OrbitalBeta
