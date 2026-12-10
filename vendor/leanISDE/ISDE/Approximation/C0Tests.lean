import ISDE.Approximation.CompactSlices
import ISDE.Approximation.SymmetrizedRows
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Extension from smooth compactly supported tests to vanishing-at-infinity
tests in Theorem 2.23 of arXiv:2408.00717v2. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Topology ZeroAtInfty

namespace ISDE.Approximation

theorem exists_compactSmooth_approx_c0 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x, ‖f x - g x‖ ≤ ε := by
  obtain ⟨h, hh, hclose⟩ := (ZeroAtInftyContinuousMap.uniformContinuous f).exists_contDiff_dist_le
    (half_pos hε)
  have hsmall : ∀ᶠ x in cocompact E, ‖f x‖ < ε / 2 := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (zero_at_infty f) (ε / 2) (half_pos hε))
  obtain ⟨K, hK, hKsmall⟩ := mem_cocompact.mp hsmall
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let r := max R 1
  let φ : ContDiffBump (0 : E) := ⟨r, r + 1,
    zero_lt_one.trans_le (le_max_right _ _), lt_add_of_pos_right _ one_pos⟩
  refine ⟨fun x => φ x * h x, φ.contDiff.mul hh, φ.hasCompactSupport.mul_right, fun x => ?_⟩
  have hdiff : ‖f x - h x‖ ≤ ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact (hclose x).le
  have hcoef : ‖1 - φ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr φ.le_one)]
    linarith [φ.nonneg (x := x)]
  have hfirst : ‖(1 - φ x) * f x‖ ≤ ε / 2 := by
    by_cases hx : x ∈ K
    · rw [φ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hx)),
        sub_self, zero_mul, norm_zero]
      exact (half_pos hε).le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans (hKsmall hx).le
  have hsecond : ‖φ x * (f x - h x)‖ ≤ ε / 2 := by
    rw [norm_mul, Real.norm_of_nonneg φ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans hdiff
  rw [show f x - φ x * h x = (1 - φ x) * f x + φ x * (f x - h x) by ring]
  exact (norm_add_le _ _).trans (by linarith)

/-- Uniform convergence on smooth compactly supported tests yields uniform
convergence on all vanishing-at-infinity tests, by the probability bound. -/
theorem UniformSmoothTestApprox.eventually_uniform_c0
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Type*}
    {p q : (n : ℕ) → X n → ProbabilityMeasure E}
    (h : UniformSmoothTestApprox p q) (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : X n,
      ‖(∫ y, f y ∂(p n x : Measure E)) - (∫ y, f y ∂(q n x : Measure E))‖ < ε := by
  obtain ⟨g, hg, hgc, hdist⟩ := exists_compactSmooth_approx_c0 f (show ε / 4 > 0 by positivity)
  have hbound (μ : Measure E) [IsProbabilityMeasure μ] :
      ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ ε / 4 := by
    have hf : Integrable (f : E → ℝ) μ := f.toBCF.integrable (μ := μ)
    have hi : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hgc
    rw [← integral_sub hf hi]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall hdist))
  filter_upwards [h g hg hgc (ε / 2) (half_pos hε)] with n hn
  intro x
  let A := ∫ y, f y ∂(p n x : Measure E)
  let B := ∫ y, g y ∂(p n x : Measure E)
  let C := ∫ y, g y ∂(q n x : Measure E)
  let D := ∫ y, f y ∂(q n x : Measure E)
  have h₁ : ‖A - B‖ ≤ ε / 4 := hbound _
  have h₂ : ‖B - C‖ < ε / 2 := hn x
  have h₃ : ‖C - D‖ ≤ ε / 4 := by rw [norm_sub_rev]; exact hbound _
  have hb := (norm_sub_le_norm_sub_add_norm_sub A B D).trans
    (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub B C D) _)
  change ‖A - D‖ < ε
  exact hb.trans_lt (by linarith)

open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Sorting preserves the sup norm, so it is a proper map to the ordered
chamber. -/
theorem isProperMap_sortedRow (K : ℕ) : IsProperMap (sortedRow : (Fin K → ℝ) → Row K) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_sortedRow, ?_⟩
  intro S hS
  obtain ⟨R, hR⟩ := (hS.image continuous_subtype_val).isBounded.subset_closedBall
    (0 : Fin K → ℝ)
  refine (isCompact_closedBall (0 : Fin K → ℝ) (max R 0)).of_isClosed_subset
    (hS.isClosed.preimage continuous_sortedRow) fun x hx => ?_
  have hxnorm : ‖(sortedRow x).val‖ ≤ max R 0 := by
    have hh := hR (mem_image_of_mem Subtype.val hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact hh.trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  let e := (Fin.revPerm : Equiv.Perm (Fin K)).trans (Tuple.sort x)
  have hcoord : (sortedRow x).val (e.symm i) = x i := by
    change x (e (e.symm i)) = x i
    rw [e.apply_symm_apply]
  rw [← hcoord]
  exact (norm_le_pi_norm _ _).trans hxnorm

private noncomputable def sortedRowCocompact (K : ℕ) : CocompactMap (Fin K → ℝ) (Row K) :=
  ⟨⟨sortedRow, continuous_sortedRow⟩,
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_sortedRow K)).2⟩

/-- Undo the symmetrization from the smooth tests by using the proper sorting
map. This gives the uniform ordered-chamber estimate in Theorem 2.23. -/
theorem eventually_uniform_ordered_c0_of_symmetric_smooth {K : ℕ} {X : ℕ → Type*}
    {p q : (n : ℕ) → X n → ProbabilityMeasure (Row K)}
    (h : UniformSmoothTestApprox
      (fun n x => (symmetrizeRowMeasure (p n x : Measure (Row K))).toProbabilityMeasure)
      (fun n x => (symmetrizeRowMeasure (q n x : Measure (Row K))).toProbabilityMeasure))
    (f : C₀(Row K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : X n,
      ‖(∫ y, f y ∂(p n x : Measure (Row K))) - (∫ y, f y ∂(q n x : Measure (Row K)))‖ < ε := by
  let g := f.comp (sortedRowCocompact K)
  have hi (μ : Measure (Row K)) :
      (∫ y, g y ∂symmetrizeRowMeasure μ) = ∫ y, f y ∂μ := by
    change (∫ y, f (sortedRow y) ∂symmetrizeRowMeasure μ) = _
    have hf : Measurable (f : Row K → ℝ) := f.continuous.measurable
    rw [← integral_map measurable_sortedRow.aemeasurable hf.aestronglyMeasurable,
      map_sortedRow_symmetrizeRowMeasure]
  filter_upwards [h.eventually_uniform_c0 g hε] with n hn
  intro x
  simpa only [Measure.coe_toProbabilityMeasure, hi] using hn x

end ISDE.Approximation
