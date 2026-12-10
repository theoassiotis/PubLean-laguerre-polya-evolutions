import ISDE.Approximation.RankOneCorner
import ISDE.Intertwiners.PositiveEscape
import ISDE.Intertwiners.PositiveFiniteLinks

/-! Corollary 2.25 on the positive chambers and its operator form
for Proposition 2.28 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory ZeroAtInfty

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

noncomputable def absoluteSortedRow {K : ℕ} (b : Row K) : WFin K :=
  nonnegativeRow (sortedRow (fun i => |b.val i|))

theorem continuous_absoluteSortedRow {K : ℕ} :
    Continuous (absoluteSortedRow : Row K → WFin K) :=
  continuous_nonnegativeRow.comp (continuous_sortedRow.comp
    (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).abs))

private theorem abs_sortedRow_coordinate {K : ℕ} (b : Row K) (i : Fin K) :
    (absoluteSortedRow b).val i = (sortedRow (fun j => |b.val j|)).val i :=
  max_eq_left (abs_nonneg _)

theorem absoluteSortedRow_orbitalRow {K : ℕ} (b : WFin K) :
    absoluteSortedRow (orbitalRow b) = b := by
  have h : (fun i => |(orbitalRow b).val i|) = (orbitalRow b).val :=
    funext fun i => abs_of_nonneg (b.property.2 i)
  rw [absoluteSortedRow, h, sortedRow_of_row, nonnegativeRow_orbitalRow]

theorem isProperMap_absoluteSortedRow (K : ℕ) :
    IsProperMap (absoluteSortedRow : Row K → WFin K) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_absoluteSortedRow, ?_⟩
  intro C hC
  obtain ⟨R, hR⟩ := (hC.image continuous_subtype_val).isBounded.subset_closedBall
    (0 : Fin K → ℝ)
  have hball : IsCompact ((Subtype.val : Row K → Fin K → ℝ) ⁻¹' Metric.closedBall 0 (max R 0)) :=
    (isClosed_row K).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  refine hball.of_isClosed_subset (hC.isClosed.preimage continuous_absoluteSortedRow) fun b hb => ?_
  have hnorm : ‖(absoluteSortedRow b).val‖ ≤ max R 0 := by
    have h := hR (mem_image_of_mem Subtype.val hb)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  change b.val ∈ Metric.closedBall 0 (max R 0)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  let a : Fin K → ℝ := fun j => |b.val j|
  let e := (Fin.revPerm : Equiv.Perm (Fin K)).trans (Tuple.sort a)
  have h : (absoluteSortedRow b).val (e.symm i) = |b.val i| := by
    exact (abs_sortedRow_coordinate b (e.symm i)).trans (congrArg a (e.apply_symm_apply i))
  change |b.val i| ≤ _
  rw [← h]
  exact (le_abs_self _).trans ((norm_le_pi_norm _ _).trans hnorm)

private noncomputable def extendPositiveC0 {K : ℕ} (f : C₀(WFin K, ℝ)) : C₀(Row K, ℝ) :=
  f.comp ⟨⟨absoluteSortedRow, continuous_absoluteSortedRow⟩,
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_absoluteSortedRow K)).2⟩

private theorem integral_extendPositiveC0 {K : ℕ} (f : C₀(WFin K, ℝ)) (μ : Measure (WFin K)) :
    (∫ b, extendPositiveC0 f b ∂μ.map orbitalRow) = ∫ b, f b ∂μ := by
  have he : Measurable (extendPositiveC0 f : Row K → ℝ) := (extendPositiveC0 f).continuous.measurable
  rw [integral_map continuous_orbitalRow.measurable.aemeasurable he.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with b
  change f (absoluteSortedRow (orbitalRow b)) = f b
  rw [absoluteSortedRow_orbitalRow]

/-- The two concrete determinant identities imply uniform approximation
on positive ordered C₀ tests without changing their values. -/
theorem eventually_uniform_positiveDACorner_approximation_at (k : ℕ)
    (hfinite : FiniteDACornerSplineIdentityAt k) (hboundary : BoundaryDACornerSplineIdentityAt k)
    (f : C₀(WFin (k+1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : WFin (n+(k+1)),
      ‖(∫ y, f y ∂positiveBoundaryLink k (embedUnscaled b)) -
        (∫ y, f y ∂positiveFiniteDACorner k (n+k) (Nat.le_add_left k n) b)‖ < ε := by
  filter_upwards [eventually_uniform_DACorner_approximation_at k hfinite hboundary (extendPositiveC0 f) hε]
    with n hn
  intro b
  have h := hn (orbitalRow b)
  rw [embedOrbitalRow_of_positive, ← map_positiveBoundaryLink, ← map_positiveFiniteDACorner,
    integral_extendPositiveC0, integral_extendPositiveC0] at h
  exact h

theorem eventually_uniform_positiveDACorner_approximation
    (hfinite : FiniteDACornerSplineIdentity) (hboundary : BoundaryDACornerSplineIdentity)
    (k : ℕ) (f : C₀(WFin (k+1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : WFin (n+(k+1)),
      ‖(∫ y, f y ∂positiveBoundaryLink k (embedUnscaled b)) -
        (∫ y, f y ∂positiveFiniteDACorner k (n+k) (Nat.le_add_left k n) b)‖ < ε :=
  eventually_uniform_positiveDACorner_approximation_at k (hfinite k) (hboundary k) f hε

/-- The uniform estimate is the norm convergence of the finite link
operators to the pullbacks of their boundary counterparts. -/
theorem tendsto_positiveDACorner_c0_norm_at (k : ℕ)
    (hfinite : FiniteDACornerSplineIdentityAt k) (hboundary : BoundaryDACornerSplineIdentityAt k)
    (f : C₀(WFin (k+1), ℝ)) :
    Tendsto (fun n =>
      ‖c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
          (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n)) f -
        pullbackUnscaled (Nat.succ_pos (n+k))
          (c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) f)‖)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_positiveDACorner_approximation_at k hfinite hboundary f (half_pos hε)]
    with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change ‖(_ : C₀(WFin (n+k+1), ℝ)).toBCF‖ ≤ ε / 2
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro b
  change ‖c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
      (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n)) f b -
    pullbackUnscaled (Nat.succ_pos (n+k))
      (c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) f) b‖ ≤ ε / 2
  rw [c0Kernel_apply, pullbackUnscaled_apply, c0Kernel_apply, norm_sub_rev]
  exact (hn b).le

theorem tendsto_positiveDACorner_c0_norm
    (hfinite : FiniteDACornerSplineIdentity) (hboundary : BoundaryDACornerSplineIdentity)
    (k : ℕ) (f : C₀(WFin (k+1), ℝ)) :
    Tendsto (fun n =>
      ‖c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
          (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n)) f -
        pullbackUnscaled (Nat.succ_pos (n+k))
          (c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) f)‖)
      atTop (𝓝 0) :=
  tendsto_positiveDACorner_c0_norm_at k (hfinite k) (hboundary k) f

/-- The positive ordered link operators converge in rank one. -/
theorem tendsto_positiveDACorner_rankOne_c0_norm (f : C₀(WFin 1, ℝ)) :
    Tendsto (fun n =>
      ‖c0Kernel (positiveFiniteDACorner 0 n (Nat.zero_le n))
          (preservesC0_positiveFiniteDACorner 0 n (Nat.zero_le n)) f -
        pullbackUnscaled (Nat.succ_pos n)
          (c0Kernel (positiveBoundaryLink 0) (preservesC0_positiveBoundaryLink 0) f)‖)
      atTop (𝓝 0) :=
  tendsto_positiveDACorner_c0_norm_at 0 finiteDACornerSplineIdentityAt_zero
    boundaryDACornerSplineIdentityAt_zero f

end ISDE.Approximation
