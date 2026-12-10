import GLNSpde.Entire.RiderValkoISDEFinite
import GLNSpde.Entire.RiderValkoLimitSPDE

/-! The actual pinned Rider–Valkó input supplies both remaining premises
of the receiving SPDE-identification theorem. No equilibrium assertion or
change of normalization is involved. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde
open Draft

/-- The actual receiving entire-function point law of the pinned RV process. -/
def riderValkoISDEEntirePointLaw (ν : ℝ) (v : UpsilonPlus) : PathLaw LPPlus :=
  positiveCanonicalPathLaw (riderValkoISDEEnhancedPointLaw ν v)

/-- Finite reverse polynomials of the actual raw native laws converge on
compact-open entire paths from the full enhanced initial data. -/
theorem tendsto_riderValkoISDEFinitePolynomials (ν : ℝ) (v : UpsilonPlus)
    (a : (n : ℕ) → WPlus (n+1))
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => finiteGLPolynomialLaw (riderValkoISDEFiniteLaw ν (a n))) atTop
      (𝓝 (riderValkoISDEEntirePointLaw ν v)) := by
  have h := (ProbabilityMeasure.continuous_map positiveCanonicalPathHomeomorph.continuous).continuousAt.tendsto.comp
    (tendsto_riderValkoISDEEnhancedPointPaths ν v a ha)
  change Tendsto (fun n => positiveCanonicalPathLaw (glFiniteEnhancedLaw (riderValkoISDEFiniteLaw ν (a n)))) atTop
    (𝓝 (riderValkoISDEEntirePointLaw ν v)) at h
  apply h.congr'
  exact Eventually.of_forall fun n => positiveCanonicalPathLaw_of_finite_graph
    ((glFiniteEnhancedLaw_graph_iff _ _).mpr rfl)

/-- The exact source-facing initial condition is convergence of the
finite normalized reverse polynomials in LP+, as in Theorem1.6. -/
theorem tendsto_riderValkoISDEFinitePolynomials_of_initialPolynomial
    (ν : ℝ) (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n+1))
    (ha : Tendsto (fun n => finiteGLPolynomial (n+1) (a n)) atTop
      (𝓝 (positiveCanonicalHomeomorph v))) :
    Tendsto (fun n => finiteGLPolynomialLaw (riderValkoISDEFiniteLaw ν (a n))) atTop
      (𝓝 (riderValkoISDEEntirePointLaw ν v)) :=
  tendsto_riderValkoISDEFinitePolynomials ν v a ((finiteGLPolynomial_tendsto_iff_enhanced v a).mp ha)

/-- The limiting RV SPDE(15)–(16) for the actual checked native process,
for every realν and every enhanced positive initial state. -/
theorem riderValkoISDEEntirePointLaw_solvesSPDE (ν : ℝ) (v : UpsilonPlus) :
    solvesSPDE Subtype.val (riderValkoISDEEntirePointLaw ν v) (rvDrift ν) 1 := by
  exact rvLimitSPDE_of_enhanced_positive_path_limit_successor ν
    (fun n => riderValkoISDEFiniteLaw ν (positiveApproximation v n))
    (fun n => riderValkoISDEFiniteLaw_solvesSDE ν (positiveApproximation v n))
    (fun n => glFiniteEnhancedLaw (riderValkoISDEFiniteLaw ν (positiveApproximation v n)))
    (riderValkoISDEEnhancedPointLaw ν v)
    (fun n => (glFiniteEnhancedLaw_graph_iff _ _).mpr rfl)
    (tendsto_riderValkoISDEEnhancedPointPaths ν v (positiveApproximation v) (tendsto_positiveApproximation v))

end GLNSpde
