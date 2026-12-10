module

public import OrbitalBeta.Boundary.FiniteBottomDirichlet

/-! Proposition3.2: convergence of orbital prefixes forces the O-V conditions.
The stronger bottom-only implication is also exported, with no interlacing
assumption on the deterministic sequence of upper rows. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

theorem exists_ovLimit_of_finiteBottomLaw_convergence (t : PositiveTheta)
    (a : Draft.Array) (μ : ProbabilityMeasure ℝ)
    (h : Tendsto (fun n => (finiteBottomKernel (.finite t) n (a n)).toProbabilityMeasure)
      atTop (𝓝 μ)) :
    ∃ ω : Omega, OVLimit a ω ∧ μ = (finiteDiagonalLaw t ω).toProbabilityMeasure := by
  simp only [finiteBottomKernel_dirichlet] at h
  exact exists_ovLimit_of_weightedTraceLaw_convergence t a μ h

theorem hasOVLimit_of_orbitalPrefixLaw_convergence (t : PositiveTheta) (a : Draft.Array)
    (h : ∀ k, ∃ μ : ProbabilityMeasure (OrbitalPrefix (k+1)),
      Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop (𝓝 μ)) :
    HasOVLimit a := by
  obtain ⟨μ,hμ⟩ := h 0
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => orbitalPrefixLaw (.finite t) 0 n a) μ hμ (continuous_bottomValue 0)
  have he : (fun n => (orbitalPrefixLaw (.finite t) 0 n a).map (bottomValue 0)) =
      (fun n => (finiteBottomKernel (.finite t) n (a n)).toProbabilityMeasure) :=
    funext (fun n => orbitalPrefixLaw_bottom (.finite t) n a)
  rw [he] at hmap
  obtain ⟨ω,hω,_⟩ := exists_ovLimit_of_finiteBottomLaw_convergence t a
    (μ.map (bottomValue 0)) hmap
  exact ⟨ω,hω⟩

end OrbitalBeta
