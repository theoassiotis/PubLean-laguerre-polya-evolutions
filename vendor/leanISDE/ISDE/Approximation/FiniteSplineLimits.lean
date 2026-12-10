import ISDE.Approximation.OrbitalUniformApprox
import ISDE.Intertwiners.OrbitalContinuity

/-! Extend (58) from strict rows to all ordered rows by the weak
limit of the actual finite orbital kernels. -/

open Filter MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ContDiff Topology

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

private def perturbRow {N : ℕ} (b : Row N) (ε : ℝ) : Row N :=
  ⟨fun i => b.val i - max ε 0 * (i.val : ℝ), by
    intro i j hij
    apply sub_le_sub (b.property hij)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (le_max_right _ _)⟩

private theorem strictAnti_perturbRow {N : ℕ} (b : Row N) {ε : ℝ} (hε : 0 < ε) :
    StrictAnti (perturbRow b ε).val := by
  intro i j hij
  change b.val j - max ε 0 * (j.val : ℝ) < b.val i - max ε 0 * (i.val : ℝ)
  have hmul : max ε 0 * (i.val : ℝ) < max ε 0 * (j.val : ℝ) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (hε.trans_le (le_max_left _ _))
  linarith [b.property hij.le]

private theorem continuous_perturbRow {N : ℕ} (b : Row N) :
    Continuous (perturbRow b) :=
  (continuous_pi fun _ => continuous_const.sub
    ((continuous_id.max continuous_const).mul continuous_const)).subtype_mk _

private theorem perturbRow_zero {N : ℕ} (b : Row N) : perturbRow b 0 = b := by
  apply Subtype.ext
  funext i
  simp [perturbRow]

/-- Strict descending rows approximate every weak descending row in the
same product topology. -/
theorem exists_strictAnti_rowApproximation {N : ℕ} (b : Row N) :
    ∃ a : ℕ → Row N, (∀ m, StrictAnti (a m).val) ∧ Tendsto a atTop (𝓝 b) := by
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  refine ⟨fun m => perturbRow b (ε m), fun m => strictAnti_perturbRow b (by dsimp [ε]; positivity), ?_⟩
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def, perturbRow_zero] using
    ((continuous_perturbRow b).tendsto 0).comp hlim

private def prefixRow {k n : ℕ} (i : Fin k) (b : Row (n+k)) : Row (n+i.val+1) :=
  ⟨splinePrefix b.val i, fun _ _ hj => b.property hj⟩

private theorem continuous_prefixRow {k n : ℕ} (i : Fin k) :
    Continuous (prefixRow (n := n) i) := by
  have h : Continuous (fun b : Row (n+k) => splinePrefix b.val i) := by
    apply continuous_pi
    intro j
    let t : Fin (n+k) := ⟨j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩
    change Continuous (fun b : Row (n+k) => b.val t)
    exact (continuous_apply t).comp continuous_subtype_val
  exact h.subtype_mk _

/-- The weak determinant identity at distinct knots, obtained by pairing
the ordered density (58) with the test. -/
def StrictFiniteDACornerSplineIdentity : Prop :=
  ∀ (k n : ℕ) (_ : 0 < n) (b : Row (n + (k + 1))) (_ : StrictAnti b.val)
      (g : (Fin (k + 1) → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g),
    (∫ y, g y ∂symmetrizeRowMeasure (finiteDACorner k (n + k) (Nat.le_add_left k n) b)) =
      weakSplineDeterminant (fun i => rankOneSpline (splinePrefix (n := n) b.val i))
        (vandermondeTest hg hs)

set_option maxHeartbeats 600000 in
/-- Repeated knots require only weak continuity and the distinct-knot
formula. No density of the repeated-knot scalar laws is needed. -/
theorem finiteDACornerSplineIdentity_of_strict
    (h : StrictFiniteDACornerSplineIdentity) : FiniteDACornerSplineIdentity := by
  intro k n hn b g hg hs
  obtain ⟨a, hstrict, ha⟩ := exists_strictAnti_rowApproximation b
  have hK := ((continuous_symmetrizeRowMeasure (k+1)).comp
    (continuous_finiteDACorner k (n+k) (Nat.le_add_left k n))).tendsto b
  let φ := (⟨⟨g, hg.continuous⟩, hs⟩ : C_c((Fin (k+1) → ℝ), ℝ)).toBoundedContinuousFunction
  have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hK.comp ha) φ
  have hscalar (i : Fin (k+1)) :
      Tendsto (fun m => (rankOneSpline (splinePrefix (n := n) (a m).val i)).toProbabilityMeasure)
        atTop (𝓝 (rankOneSpline (splinePrefix (n := n) b.val i)).toProbabilityMeasure) :=
    ((continuous_toProbabilityMeasure_rankOneSpline (n+i.val)).tendsto (prefixRow i b)).comp
      (((continuous_prefixRow i).tendsto b).comp ha)
  have hr := tendsto_weakSplineDeterminant_of_scalar_laws hscalar (vandermondeTest hg hs)
    (HasCompactSupport.mul_left (f := descendingVandermonde) hs)
  apply tendsto_nhds_unique hl
  exact hr.congr fun m => (h k n hn (a m) (hstrict m) g hg hs).symm

end ISDE.Approximation
