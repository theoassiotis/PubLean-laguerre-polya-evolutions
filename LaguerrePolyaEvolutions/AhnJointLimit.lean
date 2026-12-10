module

public import LaguerrePolyaEvolutions.AhnFiniteNormalization
public import LaguerrePolyaEvolutions.Corollary1_4Proof
public import LaguerrePolyaEvolutions.CompletedMartingales
public import GLNSpde.Boundary.PositiveGLPathMarkov
public import GLNSpde.Finite.ClosedGLUniqueness

/-! The identity-start matrix link and global GL enhanced path limit used in
Corollary 1.4. The finite normalization, canonical initial function, raw SPDE
identification and comparison of the limiting coordinate laws are checked. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- The finite matrix-to-particle link needed only at the identity start. The row
in this law is after GL edge scaling, before the additional division by rank. -/
def AhnIdentityFiniteMatrixLink : Prop :=
  ∀ n : ℕ, ∃ M : PathLaw (ComplexMatrix (n + 1)),
    startsAt M 1 ∧ solvesGLMatrix 0 M ∧
      closedGLFiniteLaw 0 (matrixIdentityRow (n + 1)) = M.map glMatrix_edgeSpectrumPath

/-- The identity-start specialization follows immediately from the full finite
matrix identification used by the SPDE paper, if supplied. -/
theorem ahnIdentityFiniteMatrixLink_of_finiteGLMatrixIdentification
    (h : finiteGLMatrixIdentification 0 (fun _ x => closedGLFiniteLaw 0 x)) :
    AhnIdentityFiniteMatrixLink := by
  intro n
  obtain ⟨M, a, hM, ha, hspec⟩ := h n 1 isUnit_one
  have ha' : a = matrixIdentityRow (n + 1) :=
    squaredSingularValues_unique _ _ _ ha (squaredSingularValues_identity (n + 1))
  subst a
  exact ⟨M, (hM M).2 rfl |>.1, (hM M).2 rfl |>.2, matrixEdgeLaw_eq_of_graphLaw hspec⟩

/-- The reference uses only the identity-start enhanced sequence. The raw
equation follows from the corresponding whole sequence of polynomial laws. -/
theorem ahnReferenceCoordinateLaw_of_identityEnhancedLimit
    (hM : AhnIdentityFiniteMatrixLink) {η : PathLaw UpsilonPlus}
    {L : ℕ → PathLaw UpsilonPlus}
    (hgraph : ∀ n, graphLaw (fun p q => ∀ t, (q t).1 = positiveEmbedding (p t).1)
      (closedGLFiniteLaw 0 (matrixIdentityRow (n + 1))) (L n))
    (hconv : Tendsto L atTop (𝓝 η)) : AhnReferenceCoordinateLaw := by
  intro ξ hξ
  let v := expNegCoordinates
  let a (n : ℕ) := matrixIdentityRow (n + 1)
  let μ := positiveCanonicalPathLaw η
  have hL (n : ℕ) : L n = glFiniteEnhancedLaw (closedGLFiniteLaw 0 (a n)) :=
    (glFiniteEnhancedLaw_graph_iff _ _).1 (hgraph n)
  have hstart : startsAt η v := by
    rw [funext hL] at hconv
    exact glFiniteEnhancedWeakLimit_startsAt 0 a v tendsto_matrixIdentityRow_enhanced η hconv
  have hstartCanonical : startsAt μ (positiveCanonicalHomeomorph v) := by
    have hc := positiveCanonicalPathHomeomorph.continuous.measurable
    change ∀ᵐ p ∂((η : Measure (Path UpsilonPlus)).map positiveCanonicalPathHomeomorph),
      p 0 = positiveCanonicalHomeomorph v
    have hset : MeasurableSet {p : Path EPlus | p 0 = positiveCanonicalHomeomorph v} :=
      (isClosed_eq (continuous_eval_const (0 : Time)) continuous_const).measurableSet
    rw [ae_map_iff hc.aemeasurable hset]
    filter_upwards [hstart] with p hp
    exact congrArg positiveCanonicalHomeomorph hp
  have hcanonical : Tendsto (fun n => positiveCanonicalPathLaw (L n)) atTop (𝓝 μ) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv positiveCanonicalPathHomeomorph.continuous
  have hraw : solvesSPDE Subtype.val μ (glDrift 0) 1 := by
    apply glSPDE_of_weakLimit_finiteGLPolynomialLaw_of_ranks (rank := fun n => n + 1) 0
      (fun n => closedGLFiniteLaw 0 (a n)) (fun n => closedGLFiniteLaw_solvesSDE 0 (a n))
    simpa only [fun n => positiveCanonicalPathLaw_of_finite_graph (hgraph n)] using hcanonical
  choose M hStartM hSDEM hLink using hM
  have hcoord : μ.map positiveRootPath = ξ.map expCoordinates :=
    positiveRootPathLaw_eq_ahnExp_of_matrixEnhancedConvergence hξ M
      (fun n => ⟨hStartM n, hSDEM n⟩) (fun n => (hLink n) ▸ hgraph n) hconv
  exact ⟨positiveCanonicalHomeomorph v, μ, isExpNeg_positiveCanonical_expNegCoordinates,
    gl_admitsLaw_of_solvesSPDE 0 hraw hstartCanonical, hcoord⟩

/-- Reference-law identification from the global enhanced path limit. -/
theorem ahnReferenceCoordinateLaw_of_jointEnhancedLimit
    (hM : AhnIdentityFiniteMatrixLink) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ x => closedGLFiniteLaw 0 x) X) : AhnReferenceCoordinateLaw := by
  obtain ⟨L, hgraph, hconv⟩ := hX expNegCoordinates (fun n => matrixIdentityRow (n + 1))
    tendsto_matrixIdentityRow_enhanced
  exact ahnReferenceCoordinateLaw_of_identityEnhancedLimit hM hgraph hconv

/-- The conditional Corollary 1.4 with the joint enhanced path limit left explicit. -/
theorem corollary1_4_of_jointEnhancedLimit
    (hU : ExpNegWeakPathLawUnique) (hM : AhnIdentityFiniteMatrixLink)
    {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ x => closedGLFiniteLaw 0 x) X) : corollary1_4 :=
  corollary1_4_of_weakUniqueness_and_referenceCoordinateLaw hU
    (ahnReferenceCoordinateLaw_of_jointEnhancedLimit hM hX)

end LaguerrePolyaEvolutions
