module

public import GLNSpde.Entire.PositiveCanonical
public import GLNSpde.Entire.PositiveApproximation
public import GLNSpde.Finite.PolynomialLimit
public import GLNSpde.Draft.Statements
public import GLNSpde.Stochastic.HomeomorphMarkov

/-! Transfer of the enhanced particle path limit to the positive
entire-function path space, as in Proposition 2.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde

open Draft

/-- The compact-open path-space homeomorphism induced by the positive
canonical-product map. -/
noncomputable def positiveCanonicalPathHomeomorph : Path UpsilonPlus ≃ₜ Path LPPlus where
  toEquiv := (Homeomorph.refl Time).continuousMapCongr positiveCanonicalHomeomorph
  continuous_toFun := by
    change Continuous (fun p : Path UpsilonPlus =>
      (⟨positiveCanonicalHomeomorph, positiveCanonicalHomeomorph.continuous⟩ : C(UpsilonPlus, LPPlus)).comp
        (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _
  continuous_invFun := by
    change Continuous (fun p : Path LPPlus =>
      (⟨positiveCanonicalHomeomorph.symm, positiveCanonicalHomeomorph.symm.continuous⟩ :
        C(LPPlus, UpsilonPlus)).comp (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _

theorem positiveCanonicalPathHomeomorph_eval (p : Path UpsilonPlus) (t : Time) (z : ℂ) :
    (positiveCanonicalPathHomeomorph p t).1.1 z = positiveProduct (p t) z :=
  positiveCanonicalHomeomorph_apply (p t) z

/-- Push an actual enhanced path law to its entire-function graph law. -/
noncomputable def positiveCanonicalPathLaw (μ : PathLaw UpsilonPlus) : PathLaw LPPlus :=
  μ.map positiveCanonicalPathHomeomorph

theorem positiveCanonicalPathLaw_graph (μ : PathLaw UpsilonPlus) :
    graphLaw (fun p q => ∀ t z, (q t).1.1 z = positiveProduct (p t) z)
      μ (positiveCanonicalPathLaw μ) :=
  ⟨positiveCanonicalPathHomeomorph, positiveCanonicalPathHomeomorph.continuous.measurable,
    Eventually.of_forall positiveCanonicalPathHomeomorph_eval, rfl⟩

theorem positiveCanonicalPathLaw_of_finite_graph {n : ℕ}
    {μ : PathLaw (WPlus n)} {ν : PathLaw UpsilonPlus}
    (h : graphLaw (fun p q => ∀ t, (q t).1 = positiveEmbedding (p t).1) μ ν) :
    positiveCanonicalPathLaw ν = finiteGLPolynomialLaw μ := by
  obtain ⟨F, hF, hGraph, hν⟩ := h
  apply Subtype.ext
  change (ν : Measure (Path UpsilonPlus)).map positiveCanonicalPathHomeomorph =
    (μ : Measure (Path (WPlus n))).map (fun p => (finiteGLPolynomial n).comp p)
  rw [← hν, Measure.map_map positiveCanonicalPathHomeomorph.continuous.measurable hF]
  apply Measure.map_congr
  filter_upwards [hGraph] with p hp
  ext t z
  have he : F p t = finitePositiveState
      ⟨scaledRow (p t).1, scaledRow_antitone (p t), scaledRow_nonneg (p t)⟩ :=
    Subtype.ext (hp t)
  change (positiveCanonicalPathHomeomorph (F p) t).1.1 z = reversePolynomial (scaledRow (p t).1) z
  rw [positiveCanonicalPathHomeomorph_eval, he, positiveProduct_finitePositiveState]

private theorem finiteGLPolynomial_eq_canonical (n : ℕ) (x : WPlus n) :
    finiteGLPolynomial n x = positiveCanonicalHomeomorph
      (finitePositiveState ⟨scaledRow x.1, scaledRow_antitone x, scaledRow_nonneg x⟩) := by
  ext z
  change reversePolynomial (scaledRow x.1) z = _
  rw [positiveCanonicalHomeomorph_apply, positiveProduct_finitePositiveState]

/-- The polynomial and enhanced forms of the initial convergence in
Propositions 2.18 and 2.4 are equivalent with exactly the same scaling. -/
theorem finiteGLPolynomial_tendsto_iff_enhanced (v : UpsilonPlus)
    (a : (n : ℕ) → WPlus (n + 1)) :
    Tendsto (fun n => finiteGLPolynomial (n + 1) (a n)) atTop (𝓝 (positiveCanonicalHomeomorph v)) ↔
      Tendsto (fun n => positiveEmbedding (a n).1) atTop (𝓝 v.1) := by
  let b (n : ℕ) := finitePositiveState
    ⟨scaledRow (a n).1, scaledRow_antitone (a n), scaledRow_nonneg (a n)⟩
  simp_rw [finiteGLPolynomial_eq_canonical]
  change Tendsto (positiveCanonicalHomeomorph ∘ b) atTop (𝓝 (positiveCanonicalHomeomorph v)) ↔
    Tendsto ((Subtype.val : UpsilonPlus → PositiveData) ∘ b) atTop (𝓝 v.1)
  rw [← positiveCanonicalHomeomorph.isEmbedding.tendsto_nhds_iff,
    ← Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]

theorem finiteGLPolynomialLaw_tendsto_of_glEnhancedPathLimit
    {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit finite X) (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n + 1))
    (ha : Tendsto (fun n => positiveEmbedding (a n).1) atTop (𝓝 v.1)) :
    Tendsto (fun n => finiteGLPolynomialLaw (finite n (a n))) atTop
      (𝓝 (positiveCanonicalPathLaw (X v))) := by
  obtain ⟨ν, hν, hlim⟩ := hX v a ha
  have hg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    ν (X v) hlim positiveCanonicalPathHomeomorph.continuous
  change Tendsto (fun n => positiveCanonicalPathLaw (ν n)) atTop
    (𝓝 (positiveCanonicalPathLaw (X v))) at hg
  simpa only [fun n => positiveCanonicalPathLaw_of_finite_graph (hν n)] using hg

/-- The source-facing weak convergence statement uses initial
polynomial convergence in the compact-open topology. -/
theorem finiteGLPolynomialLaw_tendsto_of_initialPolynomial
    {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit finite X) (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n + 1))
    (ha : Tendsto (fun n => finiteGLPolynomial (n + 1) (a n)) atTop
      (𝓝 (positiveCanonicalHomeomorph v))) :
    Tendsto (fun n => finiteGLPolynomialLaw (finite n (a n))) atTop
      (𝓝 (positiveCanonicalPathLaw (X v))) :=
  finiteGLPolynomialLaw_tendsto_of_glEnhancedPathLimit hX v a
    ((finiteGLPolynomial_tendsto_iff_enhanced v a).mp ha)

/-- The path-limit part of Proposition 2.18 follows from the enhanced
finite-to-boundary law convergence of Proposition 2.4. -/
theorem glEntirePathLimit_of_glEnhancedPathLimit
    {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit finite X) :
    glEntirePathLimit finite X (fun v => positiveCanonicalPathLaw (X v)) := by
  refine ⟨fun v => positiveCanonicalPathLaw_graph (X v), ?_⟩
  intro v a ha
  exact ⟨fun n => finiteGLPolynomialLaw (finite n (a n)),
    fun n => finiteGLPolynomialLaw_graph (finite n (a n)),
    finiteGLPolynomialLaw_tendsto_of_glEnhancedPathLimit hX v a ha⟩

/-- Proposition 2.18's SPDE conclusion for every enhanced state, from the
finite particle laws and the enhanced path convergence of Proposition 2.4. -/
theorem glSPDE_of_glEnhancedPathLimit (θ : ℝ) {finite : FiniteFamily WPlus}
    {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X) (v : UpsilonPlus) :
    solvesSPDE Subtype.val (positiveCanonicalPathLaw (X v)) (glDrift θ) 1 := by
  let a := positiveApproximation v
  have hSDE (n : ℕ) := ((hfinite n (a n) (finite n (a n))).mpr rfl).2
  exact glSPDE_of_weakLimit_finiteGLPolynomialLaw_of_ranks (rank := fun n => n + 1)
    θ (fun n => finite n (a n)) hSDE
    (finiteGLPolynomialLaw_tendsto_of_glEnhancedPathLimit hX v a (tendsto_positiveApproximation v))

/-- Proposition 2.18 from the finite weak particle laws and the full
enhanced path-limit input of Proposition 2.4. -/
theorem proposition218_of_glEnhancedPathLimit (θ : ℝ) {finite : FiniteFamily WPlus}
    {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X)
    (hFeller : isFellerDiffusion X) :
    ∃ G : UpsilonPlus → PathLaw LPPlus, glEntirePathLimit finite X G ∧
      ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
        ∀ v, isMarkovLaw K (G v) ∧ solvesSPDE Subtype.val (G v) (glDrift θ) 1 := by
  obtain ⟨_, K, hK, hMarkov, _⟩ := hFeller
  refine ⟨fun v => positiveCanonicalPathLaw (X v), glEntirePathLimit_of_glEnhancedPathLimit hX,
    fun t => transportKernel positiveCanonicalHomeomorph (K t), ?_, ?_⟩
  · intro t
    let _ := hK t
    exact isMarkovKernel_transportKernel positiveCanonicalHomeomorph (K t)
  · intro v
    exact ⟨isMarkovLaw_map_homeomorph positiveCanonicalHomeomorph
      (isMarkovLaw_of_isStrongMarkovLaw (hMarkov v)), glSPDE_of_glEnhancedPathLimit θ hfinite hX v⟩

end GLNSpde
