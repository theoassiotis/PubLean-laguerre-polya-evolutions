module

public import OrbitalBeta.Boundary.FiniteOVReduction
public import OrbitalBeta.Foundations.DirichletTraceBranching



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- The exact formerly open all-level bottom Dirichlet identity is proved. -/
theorem bottomDirichletLaw (t : PositiveTheta) : BottomDirichletLaw t :=
  finiteBottomKernel_dirichlet t

theorem extremal_finite_dirichletTraceLaw_ae_tendsto
    (t : PositiveTheta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
        atTop (𝓝 (arrayBottomLaw M)) :=
  extremal_dirichletTraceLaw_ae_tendsto_of_bottomDirichletLaw t (bottomDirichletLaw t) M hM

/-- Every finite-positive extremal coherent array has O-V limits almost surely. -/
theorem extremal_finite_ae_hasOVLimit (t : PositiveTheta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), HasOVLimit a :=
  extremal_finite_ae_hasOVLimit_of_bottomDirichletLaw t (bottomDirichletLaw t) M hM

/-- The extremal O-V parameter is unique and deterministic, with no bottom-law
or scalar moment-bound assumption remaining. -/
theorem extremal_finite_unique_ov_parameter (t : PositiveTheta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) :
    ∃! ω : Omega, ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a ω :=
  extremal_finite_unique_ov_parameter_of_bottomDirichletLaw t (bottomDirichletLaw t) M hM

/-- The bottom marginal of an extremal array is the actual Gaussian/Gamma law
of its O-V parameter. This states a scalar marginal, not joint independence. -/
theorem extremal_finite_bottomLaw_eq_diagonalLaw (t : PositiveTheta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) (ω : Omega)
    (hω : ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a ω) :
    arrayBottomLaw M = (finiteDiagonalLaw t ω).toProbabilityMeasure := by
  obtain ⟨a, ha, hb⟩ := (hω.and (extremal_finite_dirichletTraceLaw_ae_tendsto t M hM)).exists
  exact tendsto_nhds_unique hb ((ovLimit_iff_tendsto_weightedTraceLaw t a ω).mp ha)

end OrbitalBeta
