module

public import LaguerrePolyaEvolutions.AhnPathComparison
public import LaguerrePolyaEvolutions.PositiveZeros

/-! The path-law step in Corollary 1.4 of Assiotis–Li, arXiv:2611.08073v1.
The input from the joint convergence theorem is the coordinate law of one
reference weak solution. -/

@[expose] public section

open Filter MeasureTheory GLNSpde.Draft

namespace LaguerrePolyaEvolutions

/-- The reference solution starts at `exp (-z)` and has the positive-time
canonical coordinate law identified by exponentiating the Ahn ensemble. -/
def AhnReferenceCoordinateLaw : Prop :=
  ∀ (ξ : ProbabilityMeasure LinePath), IsAhnEnsembleLaw ξ →
    ∃ (g : EPlus) (μ : PathLaw EPlus), IsExpNeg g ∧
      AdmitsLaw Subtype.val (positiveDrift 0 .gl) Q g μ ∧
      μ.map positiveRootPath = ξ.map expCoordinates

/-- The uniqueness input needed from the positive martingale problem. -/
def ExpNegWeakPathLawUnique : Prop :=
  ∀ {g : EPlus}, IsExpNeg g → ∀ {μ ν : PathLaw EPlus},
    AdmitsLaw Subtype.val (positiveDrift 0 .gl) Q g μ →
    AdmitsLaw Subtype.val (positiveDrift 0 .gl) Q g ν → μ = ν

theorem expNegWeakPathLawUnique_of_theorem1_2_positive (h : theorem1_2_positive) :
    ExpNegWeakPathLawUnique := by
  intro g _ μ ν hμ hν
  obtain ⟨law, _, hLaw⟩ := h 0 .gl g
  exact (hLaw μ hμ).trans (hLaw ν hν).symm

/-- Exponentiated line laws give simultaneous positive coordinates and identify
the pushforward under the logarithms of the reciprocal zeros. -/
theorem positiveLogZerosPath_law_of_exp_coordinates {μ : PathLaw EPlus}
    {ξ : ProbabilityMeasure LinePath} (h : μ.map positiveRootPath = ξ.map expCoordinates) :
    (∀ᵐ p ∂(μ : Measure (Path EPlus)), p ∈ positiveRootPathSet) ∧
      (μ : Measure (Path EPlus)).map positiveLogZerosPath = (ξ : Measure LinePath) := by
  have hcoord : Measurable positiveRootPath := continuous_positiveRootPath.measurable
  have hpos_line := ae_lineCoordinates_pos_of_eq_exp h
  change ∀ᵐ p ∂((μ : Measure (Path EPlus)).map positiveRootPath),
    p ∈ {p : LinePath | ∀ t i, 0 < p t i} at hpos_line
  have hpos : ∀ᵐ p ∂(μ : Measure (Path EPlus)), p ∈ positiveRootPathSet := by
    have hpre := (ae_map_iff hcoord.aemeasurable measurableSet_positiveLinePaths).mp hpos_line
    simpa only [positiveRootPathSet, Set.mem_ofPred_eq, positiveRootPath_apply] using hpre
  refine ⟨hpos, ?_⟩
  have hlogs : positiveLogZerosPath =ᵐ[(μ : Measure (Path EPlus))]
      logLineCoordinates ∘ positiveRootPath := by
    filter_upwards [hpos] with p hp
    have hp' : ∀ t i, 0 < positiveRootPath p t i := fun t i => hp t i
    apply ContinuousMap.ext
    intro t
    funext i
    exact (positiveLogZerosPath_eq_log_positiveRoot hp t i).trans
      (logLineCoordinates_apply_of_pos hp' t i).symm
  calc
    (μ : Measure (Path EPlus)).map positiveLogZerosPath =
        (μ : Measure (Path EPlus)).map (logLineCoordinates ∘ positiveRootPath) :=
      Measure.map_congr hlogs
    _ = ((μ : Measure (Path EPlus)).map positiveRootPath).map logLineCoordinates :=
      (Measure.map_map measurable_logLineCoordinates hcoord).symm
    _ = (ξ : Measure LinePath) :=
      congrArg (fun ν : ProbabilityMeasure LinePath => (ν : Measure LinePath))
        (map_logLineCoordinates_of_eq_exp h)

/-- Corollary 1.4 from pairwise weak uniqueness and the reference coordinate law. -/
theorem corollary1_4_of_weakUniqueness_and_referenceCoordinateLaw
    (hU : ExpNegWeakPathLawUnique) (hRef : AhnReferenceCoordinateLaw) : corollary1_4 := by
  intro ξ hξ Ω m P F X hX h0
  let : MeasurableSpace Ω := m
  obtain ⟨g, μ, hg, hμ, hcoord⟩ := hRef ξ hξ
  have hstart : ∀ᵐ ω ∂(P : Measure Ω), X ω 0 = g := by
    filter_upwards [h0] with ω hω
    exact Subtype.ext (Subtype.ext (ContinuousMap.ext fun z => (hω z).trans (hg z).symm))
  let ν := P.map X
  have hν : AdmitsLaw Subtype.val (positiveDrift 0 .gl) Q g ν :=
    ⟨Ω, m, P, F, X, hX, hstart, rfl⟩
  have hXmap : (P : Measure Ω).map X = (μ : Measure (Path EPlus)) :=
    congrArg (fun η : PathLaw EPlus => (η : Measure (Path EPlus))) (hU hg hν hμ)
  obtain ⟨hpos, hlog⟩ := positiveLogZerosPath_law_of_exp_coordinates hcoord
  have hXm : Measurable X := hX.2.1
  have hposX : ∀ᵐ ω ∂(P : Measure Ω), X ω ∈ positiveRootPathSet := by
    apply (ae_map_iff hXm.aemeasurable measurableSet_positiveRootPathSet).mp
    rwa [hXmap]
  refine ⟨positiveZerosPath ∘ X, positiveLogZerosPath ∘ X,
    measurable_positiveZerosPath.comp hXm, measurable_positiveLogZerosPath.comp hXm, ?_, ?_⟩
  · exact hposX.mono fun _ hω t => positiveZerosPath_spec hω t
  · rw [← Measure.map_map measurable_positiveLogZerosPath hXm, hXmap]
    exact hlog

/-- The positive part of Theorem 1.2 supplies the weak uniqueness in Corollary 1.4. -/
theorem corollary1_4_of_theorem1_2_positive_and_referenceCoordinateLaw
    (hU : theorem1_2_positive) (hRef : AhnReferenceCoordinateLaw) : corollary1_4 :=
  corollary1_4_of_weakUniqueness_and_referenceCoordinateLaw
    (expNegWeakPathLawUnique_of_theorem1_2_positive hU) hRef

end LaguerrePolyaEvolutions
