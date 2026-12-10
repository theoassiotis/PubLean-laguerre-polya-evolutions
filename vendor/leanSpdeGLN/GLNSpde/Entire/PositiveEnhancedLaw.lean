module

public import GLNSpde.Entire.PositiveTraceLimit
public import GLNSpde.Finite.ClosedGLMarkov
public import GLNSpde.Finite.PositiveEntryContainment
import Mathlib.Topology.Metrizable.Uniformity

/-! Canonical enhanced finite path laws and the uniqueness clause of Proposition 2.4. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

/-- Push a finite path to the enhanced positive space using the prescribed
edge normalization at each time. -/
def glFiniteEnhancedPath {n : ℕ} (p : Path (WPlus n)) : Path UpsilonPlus :=
  (⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩ : C(WPlus n, UpsilonPlus)).comp p

theorem continuous_glFiniteEnhancedPath {n : ℕ} : Continuous (glFiniteEnhancedPath (n := n)) :=
  ContinuousMap.continuous_postcomp _

def glFiniteEnhancedLaw {n : ℕ} (μ : PathLaw (WPlus n)) : PathLaw UpsilonPlus :=
  μ.map glFiniteEnhancedPath

/-- The enhanced finite graph determines the path law uniquely. -/
theorem glFiniteEnhancedLaw_graph_iff {n : ℕ} (μ : PathLaw (WPlus n)) (ν : PathLaw UpsilonPlus) :
    graphLaw (fun p q => ∀ t, (q t).val = positiveEmbedding (p t).val) μ ν ↔
      ν = glFiniteEnhancedLaw μ := by
  constructor
  · rintro ⟨F, hF, hgraph, hν⟩
    apply Subtype.ext
    change (ν : Measure (Path UpsilonPlus)) = (μ : Measure (Path (WPlus n))).map glFiniteEnhancedPath
    rw [← hν]
    apply Measure.map_congr
    filter_upwards [hgraph] with p hp
    exact ContinuousMap.ext fun t => Subtype.ext (hp t)
  · rintro rfl
    exact ⟨glFiniteEnhancedPath, continuous_glFiniteEnhancedPath.measurable, ae_of_all _ fun _ _ => rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Strictly positive finite starts can approximate every enhanced positive
state, including states with finite particle support and excess mass. -/
theorem exists_strictGLApproximation (v : UpsilonPlus) :
    ∃ a : (n : ℕ) → StrictWPlus (n + 1),
      Tendsto (fun n => positiveEmbedding (a n).val.val) atTop (𝓝 v.val) := by
  letI : PseudoMetricSpace UpsilonPlus := TopologicalSpace.pseudoMetrizableSpacePseudoMetric UpsilonPlus
  let b (n : ℕ) := glFiniteEnhancedRow (positiveApproximation v n)
  have h (n : ℕ) : ∃ k : ℕ,
      dist (glFiniteEnhancedRow (strictWPlusApprox (positiveApproximation v n) k).val) (b n) <
        ((n : ℝ) + 1)⁻¹ := by
    have ht := (continuous_glFiniteEnhancedRow.continuousAt (x := positiveApproximation v n)).tendsto.comp
      (strictWPlusApprox_tendsto (positiveApproximation v n))
    exact ((Metric.tendsto_nhds.mp ht) _ (by positivity)).exists
  choose k hk using h
  refine ⟨fun n => strictWPlusApprox (positiveApproximation v n) (k n), ?_⟩
  have hb : Tendsto b atTop (𝓝 v) := tendsto_subtype_rng.mpr (tendsto_positiveApproximation v)
  have hdist : Tendsto (fun n => dist (glFiniteEnhancedRow
      (strictWPlusApprox (positiveApproximation v n) (k n)).val) (b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hk n).le) ?_
    have ht := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using ht
  exact tendsto_subtype_rng.mp (hb.congr_dist (by simpa only [dist_comm (b _)] using hdist))

/-- Any family satisfying the enhanced convergence clause for the same finite
laws has the same path law at every initial state. -/
theorem glEnhancedPathLimit_unique {finite : FiniteFamily WPlus} {X Y : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit finite X) (hY : glEnhancedPathLimit finite Y) : X = Y := by
  funext v
  obtain ⟨μ, hμ, hX⟩ := hX v (positiveApproximation v) (tendsto_positiveApproximation v)
  obtain ⟨ν, hν, hY⟩ := hY v (positiveApproximation v) (tendsto_positiveApproximation v)
  have he : μ = ν := funext fun n =>
    ((glFiniteEnhancedLaw_graph_iff _ _).mp (hμ n)).trans ((glFiniteEnhancedLaw_graph_iff _ _).mp (hν n)).symm
  rw [he] at hX
  exact tendsto_nhds_unique hX hY

end GLNSpde
