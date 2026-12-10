import ISDE.Intertwiners.PositiveLinks
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import OrbitalBeta.Foundations.OVApproximation
import OrbitalBeta.Foundations.OmegaChart
import OrbitalBeta.Foundations.OrbitalFeller

/-! Weak continuity of the finite and boundary links on the full and
positive chambers. Continuity of the boundary follows from the deterministic
orbital limit along any array with converging spectral coordinates. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

/-- The corner law is the row marginal of the continuous finite-prefix law.
This also applies to rows with repeated coordinates. -/
theorem continuous_finiteDACorner (k N : ℕ) (hk : k ≤ N) :
    Continuous (fun b : Row (N+1) => (finiteDACorner k N hk b).toProbabilityMeasure) := by
  let p := (Prod.snd : OrbitalPrefix (k+1) → Row (k+1)) ∘ prefixProjection k N hk
  have hp : Continuous p := continuous_snd.comp (continuous_prefixProjection k N hk)
  have h := (ProbabilityMeasure.continuous_map hp).comp
    (continuous_orbitalBetaPrefix_probabilityMeasure (.finite thetaOne) N)
  refine h.congr fun b => ?_
  apply ProbabilityMeasure.toMeasure_injective
  change (orbitalBetaPrefix (.finite thetaOne) N b).map p = finiteDACorner k N hk b
  rw [finiteDACorner, finiteOrbitalRowKernel, finiteOrbitalProjection,
    Kernel.map_apply _ measurable_snd, Kernel.map_apply _ (continuous_prefixProjection k N hk).measurable,
    Measure.map_map measurable_snd (continuous_prefixProjection k N hk).measurable]
  rfl

/-- The scalar spline varies weakly continuously in an ordered finite row. -/
theorem continuous_toProbabilityMeasure_rankOneSpline (N : ℕ) :
    Continuous (fun b : Row (N+1) => (rankOneSpline b.val).toProbabilityMeasure) := by
  have hp : Continuous (fun a : Row 1 => a.val 0) := (continuous_apply 0).comp continuous_subtype_val
  have h := (ProbabilityMeasure.continuous_map hp).comp (continuous_finiteDACorner 0 N (Nat.zero_le N))
  refine h.congr fun b => ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact finiteDACorner_bottom N b

private theorem orbitalRowBoundary_of_positiveRows (b : ∀ n, WFin (n + 1)) (n : ℕ) :
    rowBoundary (fun n => orbitalRow (b n)) n = orbitalPositive (embedUnscaled (b n)) :=
  (orbitalPositive_embedUnscaled_eq_rowBoundary _ n (b n) rfl).symm

theorem tendsto_finiteDACorner_approximateUnscaled (w : OmegaPlus) (k : ℕ) :
    Tendsto (fun n => (finiteDACorner k (k + n) (Nat.le_add_right k n)
      (orbitalRow (approximateUnscaled w (k + n)))).toProbabilityMeasure)
      atTop (𝓝 (boundaryDACorner k (orbitalPositive w)).toProbabilityMeasure) := by
  let b := approximateUnscaled w
  have h : Tendsto (rowBoundary (fun n => orbitalRow (b n))) atTop (𝓝 (orbitalPositive w)) := by
    refine ((continuous_orbitalPositive.tendsto w).comp
      (tendsto_embedScaled_approximateScaled w)).congr fun n => ?_
    change orbitalPositive (embedScaled (approximateScaled w n)) = _
    rw [orbitalRowBoundary_of_positiveRows b n, embedUnscaled]
    simp only [b, scaleFiniteRow_approximateUnscaled]
  exact tendsto_finiteDACorner_of_ovLimit (OVLimit_of_tendsto_rowBoundary h) k

/-- The boundary-to-row link is weakly continuous in the enhanced topology.
The diagonal selection keeps both the state and the selected finite row
law close to the corresponding boundary state and boundary row law. -/
theorem continuous_boundaryDACorner (k : ℕ) :
    Continuous (fun w : Omega => (boundaryDACorner k w).toProbabilityMeasure) := by
  classical
  letI := (inferInstance : TopologicalSpace Omega).metrizableSpaceMetric
  letI := (inferInstance : TopologicalSpace (ProbabilityMeasure (Row (k+1)))).metrizableSpaceMetric
  let L (w : Omega) := (boundaryDACorner k w).toProbabilityMeasure
  let F (n : ℕ) (b : Row (k+n+1)) :=
    (finiteDACorner k (k+n) (Nat.le_add_right k n) b).toProbabilityMeasure
  let a₀ (w : Omega) := (exists_ovLimit w).choose
  have ha₀ (w : Omega) : OVLimit (a₀ w) w := (exists_ovLimit w).choose_spec
  have hstate₀ (w : Omega) : Tendsto (fun n => embedOrbitalRow n (a₀ w n)) atTop (𝓝 w) :=
    (tendsto_rowBoundary_of_ovLimit (ha₀ w)).congr (rowBoundary_eq_embedOrbitalRow (a₀ w))
  apply continuous_iff_seqContinuous.mpr
  intro s w hs
  have hsmall : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (j : ℕ) : ∃ M : ℕ, ∀ n ≥ M,
      dist (embedOrbitalRow (k+n) (a₀ (s j) (k+n))) (s j) < 1 / ((j : ℝ) + 1) ∧
      dist (F n (a₀ (s j) (k+n))) (L (s j)) < 1 / ((j : ℝ) + 1) := by
    have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hshift : Tendsto (fun n => k+n) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
    have hstate := Metric.tendsto_nhds.mp
      ((hstate₀ (s j)).comp hshift) _ hp
    have hlaw := Metric.tendsto_nhds.mp (tendsto_finiteDACorner_of_ovLimit (ha₀ (s j)) k) _ hp
    exact eventually_atTop.mp (hstate.and hlaw)
  choose M hM using hchoose
  let n (j : ℕ) := j + (Finset.range (j+1)).sup M
  have hn : StrictMono n := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono (Finset.range_mono (by omega)))
  have hMj (j : ℕ) : M j ≤ n j :=
    (Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (Nat.le_add_left _ _)
  let m (j : ℕ) := k + n j
  have hm : StrictMono m := fun _ _ hij => Nat.add_lt_add_left (hn hij) _
  let u (r : ℕ) : Omega := if h : r ∈ range m then s h.choose else w
  have hu (j : ℕ) : u (m j) = s j := by
    have h : m j ∈ range m := mem_range_self j
    dsimp only [u]
    rw [dite_eq_left h]
    exact congrArg s (hm.injective h.choose_spec)
  let b (r : ℕ) := a₀ (u r) r
  have hb : Tendsto (fun r => embedOrbitalRow r (b r)) atTop (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hA := Metric.tendsto_nhds.mp hs (ε / 2) (half_pos hε)
    have hB := hsmall.eventually_lt_const (half_pos hε)
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hA.and hB)
    filter_upwards [eventually_ge_atTop (m j),
      Metric.tendsto_nhds.mp (hstate₀ w) ε hε] with r hr hw
    change dist (embedOrbitalRow r (a₀ (u r) r)) w < ε
    by_cases h : r ∈ range m
    · obtain ⟨i, rfl⟩ := h
      rw [hu i]
      have hij : j ≤ i := hm.le_iff_le.mp hr
      have hstate := (hM i (n i) (hMj i)).1
      exact (dist_triangle _ (s i) w).trans_lt (by
        change dist (embedOrbitalRow (m i) (a₀ (s i) (m i))) (s i) < _ at hstate
        linarith [(hj i hij).1, (hj i hij).2])
    · simp only [u, dite_eq_right h]
      exact hw
  have ha : Tendsto (rowBoundary b) atTop (𝓝 w) :=
    hb.congr fun r => (rowBoundary_eq_embedOrbitalRow b r).symm
  have hfinite := (tendsto_finiteDACorner_of_ovLimit (OVLimit_of_tendsto_rowBoundary ha) k).comp
    hn.tendsto_atTop
  have hlim : Tendsto (fun j => F (n j) (a₀ (s j) (m j))) atTop (𝓝 (L w)) := by
    refine hfinite.congr fun j => ?_
    change F (n j) (a₀ (u (m j)) (m j)) = _
    rw [hu j]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε),
    hsmall.eventually_lt_const (half_pos hε)] with j hj hs
  change dist (L (s j)) (L w) < ε
  have hd := (hM j (n j) (hMj j)).2
  rw [dist_comm] at hd
  exact (dist_triangle _ (F (n j) (a₀ (s j) (m j))) _).trans_lt (by
    change dist (L (s j)) (F (n j) (a₀ (s j) (m j))) < _ at hd
    linarith)

theorem continuous_boundaryDACorner_orbitalPositive (k : ℕ) :
    Continuous (fun w : OmegaPlus => (boundaryDACorner k (orbitalPositive w)).toProbabilityMeasure) :=
  (continuous_boundaryDACorner k).comp continuous_orbitalPositive

/-- Clamping is used to transport weak continuity from the whole ordered
chamber. On the supported laws it is the inverse of the positive inclusion. -/
def nonnegativeRow {N : ℕ} (b : Row N) : WFin N :=
  ⟨fun i => max (b.val i) 0, fun _ _ hij => max_le_max_right _ (b.property hij),
    fun _ => le_max_right _ _⟩

theorem continuous_nonnegativeRow {N : ℕ} : Continuous (nonnegativeRow : Row N → WFin N) :=
  (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).max continuous_const).subtype_mk _

theorem nonnegativeRow_orbitalRow {N : ℕ} (b : WFin N) :
    nonnegativeRow (orbitalRow b) = b := by
  apply Subtype.ext
  funext i
  exact max_eq_left (b.property.2 i)

private theorem map_nonnegativeRow_of_map_orbitalRow {N : ℕ} (μ : Measure (WFin N)) :
    (μ.map orbitalRow).map nonnegativeRow = μ := by
  rw [Measure.map_map continuous_nonnegativeRow.measurable continuous_orbitalRow.measurable]
  rw [show nonnegativeRow ∘ orbitalRow = id from funext nonnegativeRow_orbitalRow, Measure.map_id]

theorem continuous_positiveDALink (n : ℕ) :
    Continuous (fun b : WFin (n + 2) => (positiveDALink n b).toProbabilityMeasure) := by
  have hc := (ProbabilityMeasure.continuous_map continuous_nonnegativeRow).comp
    ((dixonAnderson_feller (.finite thetaOne) n).comp continuous_orbitalRow)
  refine hc.congr fun b => ?_
  apply Subtype.ext
  change (dixonAnderson (.finite thetaOne) n (orbitalRow b)).map nonnegativeRow = positiveDALink n b
  rw [← map_positiveDALink, map_nonnegativeRow_of_map_orbitalRow]

theorem continuous_positiveBoundaryLink (k : ℕ) :
    Continuous (fun w : OmegaPlus => (positiveBoundaryLink k w).toProbabilityMeasure) := by
  have hc := (ProbabilityMeasure.continuous_map continuous_nonnegativeRow).comp
    (continuous_boundaryDACorner_orbitalPositive k)
  refine hc.congr fun w => ?_
  apply Subtype.ext
  change (boundaryDACorner k (orbitalPositive w)).map nonnegativeRow = positiveBoundaryLink k w
  rw [← map_positiveBoundaryLink, map_nonnegativeRow_of_map_orbitalRow]

end ISDE
