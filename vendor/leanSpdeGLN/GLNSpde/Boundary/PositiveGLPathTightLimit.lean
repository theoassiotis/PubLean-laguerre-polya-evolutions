module

public import GLNSpde.Boundary.PositiveGLPathMarkov
import GLNSpde.Stochastic.PathRestart
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Identification of the unique positive continuous path limit once
the finite enhanced path laws are tight. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

private theorem glBoundaryKernel_continuous_action (θ : ℝ) (u : Time) (f : UpsilonPlus →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂glPositiveBoundaryKernel θ u x) := by
  have hc := (glPositiveBoundaryKernel_joint θ).comp
    ((continuous_const : Continuous (fun _ : UpsilonPlus => u)).prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hc

private theorem glBoundaryLaw_terminalEvent (θ : ℝ) {μ : PathLaw UpsilonPlus}
    (hμ : isMarkovLaw (glPositiveBoundaryKernel θ) μ) (s u : Time) {A : Set (Path UpsilonPlus)}
    (hA : MeasurableSet[pathFiltration s] A) :
    ((μ : Measure (Path UpsilonPlus)).restrict A).map (fun p => p (s + u)) =
      (((μ : Measure (Path UpsilonPlus)).restrict A).map (fun p => p s)).bind
        (glPositiveBoundaryKernel θ u) := by
  let τ : Path UpsilonPlus → WithTop Time := fun _ => s
  have hτ : IsStoppingTime pathFiltration τ := isStoppingTime_const pathFiltration s
  have hfin : ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), τ p ≠ ⊤ := ae_of_all _ fun _ => WithTop.coe_ne_top
  have hτA : MeasurableSet[hτ.measurableSpace] A := by
    rw [show hτ.measurableSpace = pathFiltration s from IsStoppingTime.measurableSpace_const pathFiltration s]
    exact hA
  have h := markov_stopping_terminal_measure hμ (glPositiveBoundaryKernel_markov θ)
    (glBoundaryKernel_continuous_action θ) hτ hfin u hτA
  simpa only [τ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using h

/-- The actual positive boundary semigroup and deterministic initial
state determine at most one continuous canonical Markov law. -/
theorem positiveGLBoundaryMarkovLaw_unique (θ : ℝ) (v : UpsilonPlus)
    {μ ν : PathLaw UpsilonPlus} (hμ : startsAt μ v) (hν : startsAt ν v)
    (hm : isMarkovLaw (glPositiveBoundaryKernel θ) μ) (hn : isMarkovLaw (glPositiveBoundaryKernel θ) ν) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply pathMeasure_ext_of_markov_terminals (glPositiveBoundaryKernel θ)
  · calc
      ((μ : Measure (Path UpsilonPlus)).map (fun p => p 0)) = Measure.dirac v := by
        rw [Measure.map_congr hμ, Measure.map_const, measure_univ, one_smul]
      _ = ((ν : Measure (Path UpsilonPlus)).map (fun p => p 0)) := by
        rw [Measure.map_congr hν, Measure.map_const, measure_univ, one_smul]
  · intro s u A hA
    exact glBoundaryLaw_terminalEvent θ hm s u hA
  · intro s u A hA
    exact glBoundaryLaw_terminalEvent θ hn s u hA

/-- The remaining compact-open tightness input in Proposition 2.4.
The index runs over every array of enhanced-convergent initial rows. -/
def glFiniteEnhancedPathTight (θ : ℝ) : Prop :=
  ∀ (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n + 1)),
    Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val) →
    IsTightMeasureSet (range (fun n =>
      (glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n)) : Measure (Path UpsilonPlus))))

private theorem glTightFiniteEnhancedLaws_compact (θ : ℝ) (ht : glFiniteEnhancedPathTight θ)
    (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n+1))
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    IsCompact (closure (range (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n))))) := by
  apply isCompact_closure_of_isTightMeasureSet
  change IsTightMeasureSet ((fun μ : PathLaw UpsilonPlus => (μ : Measure (Path UpsilonPlus))) ''
    range (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n))))
  rw [← range_comp]
  exact ht v a ha

private theorem exists_glBoundaryMarkovLaw_of_tight (θ : ℝ) (ht : glFiniteEnhancedPathTight θ) (v : UpsilonPlus) :
    ∃ μ : PathLaw UpsilonPlus, startsAt μ v ∧ isMarkovLaw (glPositiveBoundaryKernel θ) μ := by
  let a := positiveApproximation v
  have ha := tendsto_positiveApproximation v
  have hK := glTightFiniteEnhancedLaws_compact θ ht v a ha
  obtain ⟨μ, _, r, hr, hμ⟩ := hK.isSeqCompact (fun n => subset_closure (mem_range_self n))
  exact ⟨μ, glFiniteEnhancedWeakLimit_subsequence_startsAt θ a v ha r hr.tendsto_atTop μ hμ,
    glFiniteEnhancedWeakLimit_subsequence_isMarkov θ a v ha r hr.tendsto_atTop μ hμ⟩

set_option maxHeartbeats 700000 in
/-- Compact-open path tightness implies the full unique Feller-limit clause
of Proposition 2.4, with the checked actual positive boundary kernels. -/
theorem glEnhancedPathLimit_existsUnique_of_tight (θ : ℝ) (ht : glFiniteEnhancedPathTight θ) :
    ∃! X : PathFamily UpsilonPlus, isFellerDiffusion X ∧
      glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X := by
  let X (v : UpsilonPlus) := (exists_glBoundaryMarkovLaw_of_tight θ ht v).choose
  have hX (v : UpsilonPlus) : startsAt (X v) v ∧ isMarkovLaw (glPositiveBoundaryKernel θ) (X v) :=
    (exists_glBoundaryMarkovLaw_of_tight θ ht v).choose_spec
  have hlim : glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X := by
    intro v a ha
    let μ (n : ℕ) := glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n))
    refine ⟨μ, fun n => (glFiniteEnhancedLaw_graph_iff _ _).mpr rfl, ?_⟩
    have hK := glTightFiniteEnhancedLaws_compact θ ht v a ha
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n => subset_closure (mem_range_self n))
    intro ν _ hν
    obtain ⟨r, hr, hsub⟩ := hν.tendsto_subseq
    exact positiveGLBoundaryMarkovLaw_unique θ v
      (glFiniteEnhancedWeakLimit_subsequence_startsAt θ a v ha r hr.tendsto_atTop ν hsub) (hX v).1
      (glFiniteEnhancedWeakLimit_subsequence_isMarkov θ a v ha r hr.tendsto_atTop ν hsub) (hX v).2
  exact ⟨X, ⟨glEnhancedPathLimit_isFellerDiffusion θ hlim, hlim⟩,
    fun Y hY => glEnhancedPathLimit_unique hY.2 hlim⟩

end GLNSpde
