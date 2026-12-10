import GLNSpde.Boundary.PositiveGLISDEMarkov
import ISDE.Intertwiners.LinkDensity
import ISDE.Intertwiners.SemigroupPathModulus

/-! Corollary 2.29's uniform semigroup comparison for the GL kernels.
The finite-to-boundary Haar approximation on C₀ and the exact finite and
boundary intertwining identities give this comparison directly. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ZeroAtInfty BoundedContinuousFunction

namespace GLNSpde
open Draft

private abbrev GlPositiveCoherentFamily :=
  ISDE.CoherentFamily (E := fun n => WPlus (n+1)) glClosedOrbitalLink

private def glPositiveCoherentProjection (μ : ProbabilityMeasure UpsilonPlus) :
    GlPositiveCoherentFamily :=
  ⟨glPositiveProjections μ, glPositiveProjections_coherent μ⟩

private def glPositiveCoherentEquiv : ProbabilityMeasure UpsilonPlus ≃ GlPositiveCoherentFamily :=
  Equiv.ofBijective glPositiveCoherentProjection (by
    constructor
    · intro μ ν h
      apply glPositiveOrbitalBoundary_probability_ext
      intro k
      exact congrArg (fun q : GlPositiveCoherentFamily =>
        (q.val k : Measure (WPlus (k+1)))) h
    · intro m
      obtain ⟨μ, hμ, _⟩ := glPositiveOrbitalClassification_proved m.val m.property
      refine ⟨μ, Subtype.ext (funext fun k => ?_)⟩
      exact ProbabilityMeasure.toMeasure_injective (hμ k))

private theorem glPositiveCoherentEquiv_symm_projection (m : GlPositiveCoherentFamily) (k : ℕ) :
    glPositiveProjections (glPositiveCoherentEquiv.symm m) k = m.val k :=
  congrArg (fun q : GlPositiveCoherentFamily => q.val k) (glPositiveCoherentEquiv.apply_symm_apply m)

/-- The actual GL positive orbital links as the probability boundary
of the closed finite Haar projections. -/
def glPositiveISDEProbabilityBoundary :
    ISDE.ProbabilityBoundary (E := fun n => WPlus (n+1)) glClosedOrbitalLink UpsilonPlus where
  link := glPositiveOrbitalBoundaryLink
  link_markov _ := inferInstance
  link_consistent := glPositiveOrbitalBoundaryLink_coherent
  identify := by
    refine ⟨glPositiveCoherentEquiv, ?_, ?_⟩
    · change Measurable glPositiveCoherentProjection
      apply Measurable.subtype_mk
      apply measurable_pi_iff.mpr
      intro k
      exact ((Measure.measurable_bind' (glPositiveOrbitalBoundaryLink k).measurable).comp
        measurable_subtype_coe).subtype_mk
    · letI (n : ℕ) : SecondCountableTopology (ProbabilityMeasure (WPlus (n+1))) :=
        ISDE.secondCountableTopology_probabilityMeasure (WPlus (n+1))
      letI (n : ℕ) : BorelSpace (ProbabilityMeasure (WPlus (n+1))) :=
        ⟨(ISDE.borel_probabilityMeasure_eq_evaluation (WPlus (n+1))).symm⟩
      letI : BorelSpace (ProbabilityMeasure UpsilonPlus) :=
        ⟨(ISDE.borel_probabilityMeasure_eq_evaluation UpsilonPlus).symm⟩
      apply Continuous.measurable
      apply continuous_iff_seqContinuous.mpr
      intro m v hm
      apply (glPositiveProjections_tendsto_iff _ _).mpr
      intro k
      change Tendsto (fun n => glPositiveProjections (glPositiveCoherentEquiv.symm (m n)) k) atTop
        (𝓝 (glPositiveProjections (glPositiveCoherentEquiv.symm v) k))
      simp_rw [glPositiveCoherentEquiv_symm_projection]
      exact (((continuous_apply k).comp continuous_subtype_val).tendsto v).comp hm
  identify_apply _ _ := rfl

private theorem glPositiveISDELink_preservesC0 (k : ℕ) :
    ISDE.PreservesC0 (glPositiveISDEProbabilityBoundary.link k) :=
  glPositiveOrbitalBoundaryLink_mapsC0 k

private theorem glPositiveISDELinkOperator_eq (k : ℕ) (g : C₀(WPlus (k+1), ℝ)) :
    glPositiveISDEProbabilityBoundary.linkOperator glPositiveISDELink_preservesC0 k g =
      glBoundaryLinkedC0 k g := by
  ext x
  rw [ISDE.ProbabilityBoundary.linkOperator_apply, glBoundaryLinkedC0_apply]
  rfl

/-- The operator error at a finite rank, on exact pullbacks of the
enhanced boundary tests. -/
private def glISDESemigroupError (θ : ℝ) (n : ℕ) (t : Time) :
    C₀(UpsilonPlus, ℝ) →L[ℝ] C₀(WPlus (n+1), ℝ) :=
  ((glFiniteISDESemigroup_isFeller θ n).operator t).comp (glFiniteEnhancedPullback n) -
    (glFiniteEnhancedPullback n).comp ((glBoundaryISDESemigroup_isFeller θ).operator t)

private theorem glISDESemigroupError_norm (θ : ℝ) (n : ℕ) (t : Time) (f : C₀(UpsilonPlus, ℝ)) :
    ‖glISDESemigroupError θ n t f‖ ≤ 2 * ‖f‖ := by
  change ‖(glFiniteISDESemigroup_isFeller θ n).operator t (glFiniteEnhancedPullback n f) -
    glFiniteEnhancedPullback n ((glBoundaryISDESemigroup_isFeller θ).operator t f)‖ ≤ _
  have h₁ := ((glFiniteISDESemigroup_isFeller θ n).norm_operator_apply_le t
    (glFiniteEnhancedPullback n f)).trans (norm_glFiniteEnhancedPullback_le n f)
  have h₂ := (norm_glFiniteEnhancedPullback_le n _).trans
    ((glBoundaryISDESemigroup_isFeller θ).norm_operator_apply_le t f)
  exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])

private theorem glISDESemigroupError_linked (θ : ℝ) (k : ℕ) (g : C₀(WPlus (k+1), ℝ))
    (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ T, ‖glISDESemigroupError θ n t (glBoundaryLinkedC0 k g)‖ < ε := by
  let F := glFiniteISDESemigroup_isFeller θ k
  have hflow (t : Time) (y : WPlus (k+1)) :
      F.operator t g y = closedGLTransitionAction θ t g.toBCF y := by
    rw [ISDE.IsFeller.operator_apply]
    exact closedGLTransitionKernel_integral θ t g.toBCF y
  have h := glLinkedC0_semigroupApprox θ k g (fun t => F.operator t g)
    (F.continuous_operator g) hflow T (half_pos hε)
  have hshift : ∀ᶠ m : ℕ in atTop, ∀ t ≤ T,
      ‖glISDESemigroupError θ (k+m) t (glBoundaryLinkedC0 k g)‖ < ε := by
    filter_upwards [h] with m hm
    intro t ht
    apply lt_of_le_of_lt _ (half_lt_self hε)
    change ‖(glISDESemigroupError θ (k+m) t (glBoundaryLinkedC0 k g)).toBCF‖ ≤ ε / 2
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change ‖(glFiniteISDESemigroup_isFeller θ (k+m)).operator t
        (glFiniteEnhancedPullback (k+m) (glBoundaryLinkedC0 k g)) x -
        glFiniteEnhancedPullback (k+m) ((glBoundaryISDESemigroup_isFeller θ).operator t
          (glBoundaryLinkedC0 k g)) x‖ ≤ ε / 2
    rw [ISDE.IsFeller.operator_apply, glFiniteEnhancedPullback_apply, ISDE.IsFeller.operator_apply]
    simp_rw [glFiniteEnhancedPullback_apply]
    exact (hm t ht x).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hshift
  filter_upwards [eventually_ge_atTop (k+N)] with n hn
  have he : k+(n-k) = n := Nat.add_sub_of_le (by omega)
  let good (rank : ℕ) : Prop := ∀ t ≤ T, ‖glISDESemigroupError θ rank t (glBoundaryLinkedC0 k g)‖ < ε
  change good n
  have hn' : good (k+(n-k)) := hN (n-k) (by omega)
  rwa [he] at hn'

private def glSemigroupApproximationTests (θ : ℝ) (T : Time) : Submodule ℝ C₀(UpsilonPlus, ℝ) where
  carrier := {f | ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ≤ T,
    ‖glISDESemigroupError θ n t f‖ < ε}
  zero_mem' := fun ε hε => Eventually.of_forall fun n t _ => by simp [hε]
  add_mem' := by
    intro f g hf hg ε hε
    filter_upwards [hf (ε/2) (half_pos hε), hg (ε/2) (half_pos hε)] with n hfn hgn
    intro t ht
    rw [map_add]
    exact (norm_add_le _ _).trans_lt (by linarith only [hfn t ht, hgn t ht])
  smul_mem' := by
    intro a f hf ε hε
    have ha : 0 < ‖a‖ + 1 := by positivity
    filter_upwards [hf (ε/(‖a‖+1)) (div_pos hε ha)] with n hn
    intro t ht
    rw [map_smul, norm_smul]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt ?_
    exact ((mul_lt_mul_of_pos_left (hn t ht) ha)).trans_eq (by field_simp)

/-- All-start approximation in supremum norm, uniform on bounded time
windows, for every boundary C₀ test. -/
theorem glISDEUniformSemigroupApproximation (θ : ℝ) :
    ISDE.UniformSemigroupApproximation (glBoundaryISDESemigroup_isFeller θ)
      (glFiniteISDESemigroup_isFeller θ) glFiniteEnhancedPullback := by
  intro f T ε hε
  let B := glPositiveISDEProbabilityBoundary
  let D := Submodule.span ℝ (B.linkTests glPositiveISDELink_preservesC0)
  have hD : D ≤ glSemigroupApproximationTests θ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, g, rfl⟩
    rw [glPositiveISDELinkOperator_eq]
    exact fun δ hδ => glISDESemigroupError_linked θ k g T hδ
  have hdense := B.dense_linkTests glPositiveISDELink_preservesC0
  obtain ⟨g, hg, hnear⟩ := Metric.mem_closure_iff.mp (hdense f) (ε/4) (by positivity)
  have hfg : ‖f - g‖ < ε/4 := by simpa only [dist_eq_norm] using hnear
  have hlim := (hD hg) (ε/2) (half_pos hε)
  filter_upwards [hlim] with n hn
  intro t ht
  change ‖glISDESemigroupError θ n t f‖ < ε
  let E := glISDESemigroupError θ n t
  have he : E f = E (f - g) + E g := by rw [← map_add, sub_add_cancel]
  have hb := glISDESemigroupError_norm θ n t (f - g)
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith only [hb, hn t ht, hfg])

end GLNSpde
