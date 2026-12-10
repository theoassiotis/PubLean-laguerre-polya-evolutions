module

public import LaguerrePolyaEvolutions.AhnPathComparison
public import GLNSpde.Entire.PositivePathLimit
public import GLNSpde.Finite.MatrixGLClosedStarts

/-! The finite-rank matching for Definition 1.3 and Corollary 1.4 of
Assiotis–Li, arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory
open GLNSpde GLNSpde.Draft
open scoped BigOperators Topology Matrix

namespace LaguerrePolyaEvolutions

/-- Divide the time-changed GL particle path by its rank, using the same
normalization as the enhanced positive embedding. -/
noncomputable def rankNormalizePositivePath {n : ℕ} (p : Path (WPlus n)) : FiniteLinePath n :=
  ⟨fun t => scaledRow (p t).val, continuous_pi fun i =>
    ((continuous_apply i).comp (continuous_subtype_val.comp p.continuous)).div_const n⟩

@[simp] theorem rankNormalizePositivePath_apply {n : ℕ} (p : Path (WPlus n)) (t : Time) (i : Fin n) :
    rankNormalizePositivePath p t i = (p t).val i / n := rfl

theorem continuous_rankNormalizePositivePath {n : ℕ} :
    Continuous (rankNormalizePositivePath (n := n)) := by
  let normalize : C(WPlus n, Fin n → ℝ) := ⟨fun x => scaledRow x.val,
    continuous_pi fun i => by
      have hi : Continuous (fun x : WPlus n => x.val i) :=
        (continuous_apply i : Continuous (fun y : Fin n → ℝ => y i)).comp continuous_subtype_val
      exact hi.div_const (n : ℝ)⟩
  exact ContinuousMap.continuous_postcomp normalize

/-- The pinned sorted matrix-edge observation followed by the single rank
division in equation (9). -/
noncomputable def normalizedMatrixEdgeLaw {n : ℕ} (M : PathLaw (ComplexMatrix n)) :
    PathLaw (Fin n → ℝ) :=
  (M.map glMatrix_edgeSpectrumPath).map rankNormalizePositivePath

/-- At every rank, the identity-start matrix law and the ordered spectral
chart determine the Ahn finite law. -/
theorem IsAhnFiniteLaw.unique {n : ℕ} {μ ν : PathLaw (Fin (n + 1) → ℝ)}
    (hμ : IsAhnFiniteLaw n μ) (hν : IsAhnFiniteLaw n ν) : μ = ν := by
  obtain ⟨M, hM₀, hM, f, _, hf, hμ⟩ := hμ
  obtain ⟨N, hN₀, hN, g, _, hg, hν⟩ := hν
  have hMN := glMatrix_law_unique (1 : ComplexMatrix (n + 1)) hM₀ hM hN₀ hN
  subst N
  have he : f =ᵐ[(M : Measure (Path (ComplexMatrix (n + 1))))] g := by
    filter_upwards [hf, hg] with Y hYf hYg
    ext t i
    obtain ⟨x, hx, _, hfx⟩ := hYf t
    obtain ⟨y, hy, _, hgy⟩ := hYg t
    rw [hfx i, hgy i, squaredSingularValues_unique _ _ _ hx hy]
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hμ, ← hν]
  exact Measure.map_congr he

/-- The exponentiated finite Ahn law is exactly the normalized sorted spectrum
of any legal solution of the pinned matrix equation with drift zero. -/
theorem IsAhnFiniteLaw.exp_eq_normalizedMatrixEdgeLaw {n : ℕ}
    {μ : PathLaw (Fin (n + 1) → ℝ)} (hμ : IsAhnFiniteLaw n μ)
    {M : PathLaw (ComplexMatrix (n + 1))} (hM₀ : startsAt M 1) (hM : solvesGLMatrix 0 M) :
    μ.map expCoordinates = normalizedMatrixEdgeLaw M := by
  obtain ⟨N, hN₀, hN, f, hfm, hf, hmap⟩ := hμ.exists_normalizedGraph
  have hNM := glMatrix_law_unique (1 : ComplexMatrix (n + 1)) hN₀ hN hM₀ hM
  subst N
  have he : f =ᵐ[(M : Measure (Path (ComplexMatrix (n + 1))))]
      rankNormalizePositivePath ∘ glMatrix_edgeSpectrumPath := by
    filter_upwards [hf] with Y hY
    ext t i
    obtain ⟨x, hx, _, hfx⟩ := hY t
    have hx' : x = glMatrix_sortedGram (Y (t / 4)) :=
      squaredSingularValues_unique _ _ _ hx (glMatrix_sortedGram_spec _)
    simp only [Function.comp_apply, rankNormalizePositivePath_apply, glMatrix_edgeSpectrumPath_apply,
      hfx, hx', Nat.cast_add, Nat.cast_one, mul_comm]
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hmap]
  change _ = (((M : Measure (Path (ComplexMatrix (n + 1)))).map glMatrix_edgeSpectrumPath).map
    rankNormalizePositivePath)
  rw [Measure.map_map continuous_rankNormalizePositivePath.measurable
    continuous_glMatrix_edgeSpectrumPath.measurable]
  exact Measure.map_congr he

/-- A matrix-edge graph law determines the finite particle path before rank division. -/
theorem matrixEdgeLaw_eq_of_graphLaw {n : ℕ} {M : PathLaw (ComplexMatrix n)} {ν : PathLaw (WPlus n)}
    (h : graphLaw (fun Y q => ∀ t : Time, ∃ x : WPlus n,
        squaredSingularValues (Y (t / 4)) x ∧
        ∀ i, (q t).val i = Real.exp (-(n : ℝ) * (t : ℝ) / 2) * x.val i) M ν) :
    ν = M.map glMatrix_edgeSpectrumPath := by
  obtain ⟨f, _, hf, hmap⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hmap]
  apply Measure.map_congr
  filter_upwards [hf] with Y hY
  apply ContinuousMap.ext
  intro t
  obtain ⟨x, hx, hfx⟩ := hY t
  have hx' : x = glMatrix_sortedGram (Y (t / 4)) :=
    squaredSingularValues_unique _ _ _ hx (glMatrix_sortedGram_spec _)
  apply Subtype.ext
  funext i
  rw [hfx i, glMatrix_edgeSpectrumPath_apply, hx']

/-- The squared spectrum of the identity matrix is the constant unit row. -/
def matrixIdentityRow (n : ℕ) : WPlus n :=
  ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => zero_le_one⟩

theorem squaredSingularValues_identity (n : ℕ) :
    squaredSingularValues (1 : ComplexMatrix n) (matrixIdentityRow n) := by
  simp [squaredSingularValues, matrixIdentityRow, Matrix.charpoly_one]

/-- The enhanced initial state whose canonical product is `exp (-z)`. -/
def expNegCoordinates : UpsilonPlus :=
  ⟨((fun _ => 0), 1), ⟨⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩, summable_zero, by simp⟩⟩

theorem isExpNeg_positiveCanonical_expNegCoordinates :
    IsExpNeg (positiveCanonicalHomeomorph expNegCoordinates) := by
  intro z
  rw [positiveCanonicalHomeomorph_apply]
  simp [positiveProduct, expNegCoordinates]

/-- The identity-start rows have all their normalized mass equal to one,
while each fixed reciprocal-root coordinate vanishes in the limit. -/
theorem tendsto_matrixIdentityRow_enhanced :
    Tendsto (fun n : ℕ => positiveEmbedding (matrixIdentityRow (n + 1)).val) atTop
      (𝓝 expNegCoordinates.val) := by
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    have hscale : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine hscale.congr' ((eventually_ge_atTop i).mono fun n hn => ?_)
    have hi : i < n + 1 := Nat.lt_succ_of_le hn
    simp only [zeroPad, dite_eq_left hi, scaledRow, matrixIdentityRow,
      Nat.cast_add, Nat.cast_one]
  · have he (n : ℕ) : (positiveEmbedding (matrixIdentityRow (n + 1)).val).2 = 1 := by
      change (∑ _ : Fin (n + 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [nsmul_eq_mul, hn]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
      (Eventually.of_forall fun n => (he n).symm)

/-- Once the matrix-to-particle graph identification holds, equation (9)
matches the corresponding finite particle law from the unit row. -/
theorem IsAhnFiniteLaw.exp_eq_of_finiteGLMatrixIdentification {n : ℕ}
    {μ : PathLaw (Fin (n + 1) → ℝ)} (hμ : IsAhnFiniteLaw n μ)
    {finite : FiniteFamily WPlus} (hfinite : finiteGLMatrixIdentification 0 finite) :
    μ.map expCoordinates = (finite n (matrixIdentityRow (n + 1))).map rankNormalizePositivePath := by
  obtain ⟨M, a, hM, ha, hgraph⟩ := hfinite n 1 isUnit_one
  have ha' : a = matrixIdentityRow (n + 1) :=
    squaredSingularValues_unique _ _ _ ha (squaredSingularValues_identity (n + 1))
  subst a
  have hMs := (hM M).2 rfl
  rw [hμ.exp_eq_normalizedMatrixEdgeLaw hMs.1 hMs.2, normalizedMatrixEdgeLaw,
    matrixEdgeLaw_eq_of_graphLaw hgraph]

/-- Ahn's prefix convergence is along the normalized edge laws of any legal
identity-start GL matrix family of drift zero. -/
theorem IsAhnEnsembleLaw.tendsto_normalizedMatrixEdgePrefixes {ξ : ProbabilityMeasure LinePath}
    (hξ : IsAhnEnsembleLaw ξ) (M : (n : ℕ) → PathLaw (ComplexMatrix (n + 1)))
    (hM : ∀ n, startsAt (M n) 1 ∧ solvesGLMatrix 0 (M n))
    (k : ℕ) (ε T : Time) (hε : 0 < ε) (hεT : ε < T) :
    Tendsto (fun n : ℕ => (normalizedMatrixEdgeLaw (M (k + n))).map
      (restrictFinite ε T (k := k + 1) (by omega)))
      atTop (𝓝 ((ξ.map expCoordinates).map (restrictInfinite (k := k + 1) hε))) := by
  obtain ⟨μ, hμ, hconv⟩ := hξ.exists_expPrefixConvergence
  have he (n : ℕ) : (μ n).map expCoordinates = normalizedMatrixEdgeLaw (M n) :=
    (hμ n).exp_eq_normalizedMatrixEdgeLaw (hM n).1 (hM n).2
  simpa only [he] using hconv k ε T hε hεT

/-- The joint canonical-root prefix convergence from the matrix spectra
identifies the full canonical coordinate law with the exponentiated Ahn law. -/
theorem positiveRootPathLaw_eq_ahnExp_of_matrixEdgePrefixConvergence
    {ξ : ProbabilityMeasure LinePath} (hξ : IsAhnEnsembleLaw ξ) {ν : PathLaw EPlus}
    (M : (n : ℕ) → PathLaw (ComplexMatrix (n + 1)))
    (hM : ∀ n, startsAt (M n) 1 ∧ solvesGLMatrix 0 (M n))
    (hν : ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
      Tendsto (fun n : ℕ => (normalizedMatrixEdgeLaw (M (k + n))).map
        (restrictFinite ε T (k := k + 1) (by omega)))
        atTop (𝓝 ((ν.map positiveRootPath).map (restrictInfinite (k := k + 1) hε)))) :
    ν.map positiveRootPath = ξ.map expCoordinates := by
  apply linePathLaw_ext_of_windowPrefixes
  intro k ε T hε hεT
  exact tendsto_nhds_unique (hν k ε T hε hεT)
    (hξ.tendsto_normalizedMatrixEdgePrefixes M hM k ε T hε hεT)

/-- A finite prefix of the enhanced canonical root path uses exactly one
division by rank, as in the finite Ahn normalization. -/
theorem normalizedWindow_eq_of_enhanced_graph {n k : ℕ} {ε T : Time} (hε : 0 < ε)
    (hkn : k ≤ n) {P : PathLaw (WPlus n)} {Q : PathLaw UpsilonPlus}
    (hgraph : graphLaw (fun p q => ∀ t, (q t).val = positiveEmbedding (p t).val) P Q) :
    ((positiveCanonicalPathLaw Q).map positiveRootPath).map (restrictInfinite (k := k) (T := T) hε) =
      (P.map rankNormalizePositivePath).map (restrictFinite ε T hkn) := by
  obtain ⟨f, hf, hfgraph, hfmap⟩ := hgraph
  have hcanonical := positiveCanonicalPathHomeomorph.continuous.measurable
  have hroot := continuous_positiveRootPath.measurable
  have hinfinite := (continuous_restrictInfinite (T := T) hε k).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [positiveCanonicalPathLaw, ProbabilityMeasure.toMeasure_map]
  rw [← hfmap, Measure.map_map hcanonical hf, Measure.map_map hroot (hcanonical.comp hf),
    Measure.map_map hinfinite (hroot.comp (hcanonical.comp hf)),
    Measure.map_map (continuous_restrictFinite ε T hkn).measurable
      continuous_rankNormalizePositivePath.measurable]
  apply Measure.map_congr
  filter_upwards [hfgraph] with p hp
  ext t i
  change positiveRoot (positiveCanonicalHomeomorph (f p t.val)) (i : ℕ) =
    scaledRow (p t.val).val (Fin.castLE hkn i)
  simp only [positiveRoot, positiveCoordinates, Homeomorph.symm_apply_apply]
  rw [hp t.val]
  have hi : (i : ℕ) < n := i.isLt.trans_le hkn
  simp only [positiveEmbedding, zeroPad, dite_eq_left hi]
  rfl

/-- The joint enhanced convergence of the normalized matrix spectra supplies
the canonical reference coordinate law in Corollary 1.4. -/
theorem positiveRootPathLaw_eq_ahnExp_of_matrixEnhancedConvergence
    {ξ : ProbabilityMeasure LinePath} (hξ : IsAhnEnsembleLaw ξ)
    (M : (n : ℕ) → PathLaw (ComplexMatrix (n + 1)))
    (hM : ∀ n, startsAt (M n) 1 ∧ solvesGLMatrix 0 (M n))
    {L : ℕ → PathLaw UpsilonPlus} {η : PathLaw UpsilonPlus}
    (hgraph : ∀ n, graphLaw (fun p q => ∀ t, (q t).val = positiveEmbedding (p t).val)
      ((M n).map glMatrix_edgeSpectrumPath) (L n))
    (hL : Tendsto L atTop (𝓝 η)) :
    (positiveCanonicalPathLaw η).map positiveRootPath = ξ.map expCoordinates := by
  apply positiveRootPathLaw_eq_ahnExp_of_matrixEdgePrefixConvergence hξ M hM
  intro k ε T hε hεT
  have hk : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    by simpa only [Nat.add_comm k] using tendsto_add_atTop_nat k
  have hL' : Tendsto (fun n => L (k + n)) atTop (𝓝 η) := hL.comp hk
  have hcanonical : Tendsto (fun n => positiveCanonicalPathLaw (L (k + n))) atTop
      (𝓝 (positiveCanonicalPathLaw η)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hL'
      positiveCanonicalPathHomeomorph.continuous
  have hroot := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hcanonical
    continuous_positiveRootPath
  have hprefix := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hroot
    (continuous_restrictInfinite (T := T) hε (k + 1))
  exact hprefix.congr' (Eventually.of_forall fun n =>
    normalizedWindow_eq_of_enhanced_graph hε (by omega) (hgraph (k + n)))

/-- The matrix-to-particle identification and enhanced path limit give the
Ahn comparison at the canonical initial function `exp (-z)`. -/
theorem positiveRootPathLaw_eq_ahnExp_of_finiteMatrixIdentification_and_enhancedLimit
    {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hfinite : finiteGLMatrixIdentification 0 finite) (hX : glEnhancedPathLimit finite X)
    {ξ : ProbabilityMeasure LinePath} (hξ : IsAhnEnsembleLaw ξ) :
    (positiveCanonicalPathLaw (X expNegCoordinates)).map positiveRootPath =
      ξ.map expCoordinates := by
  obtain ⟨L, hgraph, hconv⟩ :=
    hX expNegCoordinates (fun n => matrixIdentityRow (n + 1)) tendsto_matrixIdentityRow_enhanced
  have hmatch (n : ℕ) : ∃ M : PathLaw (ComplexMatrix (n + 1)),
      (startsAt M 1 ∧ solvesGLMatrix 0 M) ∧
        finite n (matrixIdentityRow (n + 1)) = M.map glMatrix_edgeSpectrumPath := by
    obtain ⟨M, a, hM, ha, hspec⟩ := hfinite n 1 isUnit_one
    have ha' : a = matrixIdentityRow (n + 1) :=
      squaredSingularValues_unique _ _ _ ha (squaredSingularValues_identity (n + 1))
    subst a
    exact ⟨M, (hM M).2 rfl, matrixEdgeLaw_eq_of_graphLaw hspec⟩
  choose M hM hmatch using hmatch
  exact positiveRootPathLaw_eq_ahnExp_of_matrixEnhancedConvergence hξ M hM
    (fun n => (hmatch n) ▸ hgraph n) hconv

end LaguerrePolyaEvolutions
