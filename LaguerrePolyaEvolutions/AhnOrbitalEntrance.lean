import LaguerrePolyaEvolutions.AhnFiniteNormalization
import LaguerrePolyaEvolutions.AhnFiniteRankApproximation
import GLNSpde.Boundary.PositiveGLFixedTimeLimit
import GLNSpde.Boundary.PositiveGLISDEPathLimit
import GLNSpde.Entire.GLPositiveTimeMass

/-! Positive-time marginals for the GL entrance from the identity start.
The finite orbital links preserve upper coordinate bounds by interlacing. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory BigOperators
open GLNSpde GLNSpde.Draft

namespace LaguerrePolyaEvolutions

private theorem ae_closedOrbitalLink_interlaces (k : ℕ) (x : WPlus (k + 2)) :
    ∀ᵐ y ∂glClosedOrbitalLink k x,
      ∀ j : Fin (k + 1), x.val j.succ ≤ y.val j ∧ y.val j ≤ x.val j.castSucc := by
  have h := ((OrbitalBeta.dixonAnderson_spec (.finite glOrbitalTheta)).2 k (glOrbitalRow x)).1
  rw [← glClosedOrbitalLink_map_signed] at h
  exact (ae_of_ae_map continuous_glOrbitalRow.measurable.aemeasurable h).mono fun _ h => h

private theorem ae_positiveDownRowKernel_bounds (k : ℕ) (c : ℝ) :
    ∀ (m : ℕ) (x : WPlus (k + m + 1)), (∀ j, c ≤ x.val j) →
    ∀ᵐ y ∂glPositiveDownRowKernel k m x,
      ∀ j : Fin (k + 1), c ≤ y.val j ∧ y.val j ≤ x.val (Fin.castLE (by omega) j) := by
  intro m
  induction m with
  | zero =>
      intro x hx
      rw [glPositiveDownRowKernel, Kernel.id_apply]
      filter_upwards [ae_eq_dirac (a := x) id] with y hy
      change y = x at hy
      subst y
      intro j
      exact ⟨hx j, le_rfl⟩
  | succ m ih =>
      intro x hx
      rw [glPositiveDownRowKernel]
      apply Kernel.ae_comp_of_ae_ae
      · have hc (j : Fin (k + 1)) : Continuous (fun y : WPlus (k + 1) => y.val j) :=
          (continuous_apply j).comp continuous_subtype_val
        simp only [Set.ofPred_forall, Set.ofPred_and]
        exact (isClosed_iInter fun j =>
          (isClosed_le continuous_const (hc j)).inter
            (isClosed_le (hc j) continuous_const)).measurableSet
      · filter_upwards [ae_closedOrbitalLink_interlaces (k + m) x] with z hz
        filter_upwards [ih z (fun j => (hx _).trans (hz j).1)] with y hy
        intro j
        exact ⟨(hy j).1, (hy j).2.trans (hz _).2⟩

private theorem positiveDownRowKernel_identity (k m : ℕ) :
    glPositiveDownRowKernel k m (matrixIdentityRow (k + m + 1)) =
      Measure.dirac (matrixIdentityRow (k + 1)) := by
  have h : id =ᵐ[glPositiveDownRowKernel k m (matrixIdentityRow (k + m + 1))]
      fun _ => matrixIdentityRow (k + 1) := by
    filter_upwards [ae_positiveDownRowKernel_bounds k 1 m (matrixIdentityRow (k + m + 1))
      (fun _ => le_rfl)] with y hy
    apply Subtype.ext
    funext j
    exact le_antisymm (hy j).2 (hy j).1
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using Measure.map_congr h

/-- Every finite orbital projection of the identity-start enhanced state is
the corresponding unit row. The limit uses the same unscaled corner links
as the GL semigroup intertwining. -/
theorem glPositiveOrbitalBoundaryLink_expNegCoordinates (k : ℕ) :
    glPositiveOrbitalBoundaryLink k expNegCoordinates =
      Measure.dirac (matrixIdentityRow (k + 1)) := by
  have h := glPositiveFiniteOrbitalLaw_tendsto (fun n => matrixIdentityRow (n + 1))
    expNegCoordinates tendsto_matrixIdentityRow_enhanced k
  have hconst (m : ℕ) :
      glPositiveFiniteOrbitalLaw k m (matrixIdentityRow (k + m + 1)) =
        diracProba (matrixIdentityRow (k + 1)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact positiveDownRowKernel_identity k m
  simp only [hconst] at h
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h tendsto_const_nhds)

private theorem glBoundaryPathFamily_fixedTime (θ : ℝ) (v : UpsilonPlus) (t : Time) :
    evaluationLaw (glBoundaryPathFamily θ v) t =
      (glPositiveBoundaryKernel θ t v).toProbabilityMeasure := by
  let a := positiveApproximation v
  have ha := tendsto_positiveApproximation v
  obtain ⟨μ, hgraph, hμ⟩ := (glBoundaryPathFamily_spec θ).2 v a ha
  have hpath := hμ.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)
  have he := ((ProbabilityMeasure.continuous_map (continuous_eval_const t)).tendsto
    (glBoundaryPathFamily θ v)).comp hpath
  have htime (n : ℕ) : evaluationLaw (glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n))) t =
      glPositiveFiniteEnhancedTimeLaw θ t (a n) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [evaluationLaw, glFiniteEnhancedLaw, glPositiveFiniteEnhancedTimeLaw,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (ContinuousMap.measurable_eval t) continuous_glFiniteEnhancedPath.measurable]
    rfl
  apply tendsto_nhds_unique (he.congr fun n => htime n)
  exact glPositiveFiniteEnhancedTimeLaw_tendsto_kernel θ t a v ha

private theorem ae_closedGLTransitionKernel_identity_positive (θ : ℝ) (t : Time) (k : ℕ) :
    ∀ᵐ w ∂closedGLTransitionKernel θ t (matrixIdentityRow (k + 1)), 0 < w.val (Fin.last k) := by
  let x : PositiveFiniteRow (k + 1) := ⟨matrixIdentityRow (k + 1), fun _ => zero_lt_one⟩
  change ∀ᵐ w ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus (k + 1)))).map
    (fun p => p t), 0 < w.val (Fin.last k)
  rw [closedGLFiniteLaw_eq_positive θ x]
  have hpos : ∀ᵐ p ∂(positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus (k + 1)))),
      0 < (p t).val (Fin.last k) := by
    let a := positiveFiniteRowLog x
    change ∀ᵐ p ∂(closedLogNoiseMeasure θ a.val a.property).map
      (closedPositivePath θ a.val a.property), 0 < (p t).val (Fin.last k)
    have hc : Continuous (fun p : Path (WPlus (k + 1)) => (p t).val (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp (continuous_subtype_val.comp (continuous_eval_const t))
    have hm : MeasurableSet {p : Path (WPlus (k + 1)) | 0 < (p t).val (Fin.last k)} :=
      (isOpen_lt continuous_const hc).measurableSet
    exact (ae_map_iff (closedPositivePath_measurable _ _ _).aemeasurable hm).mpr
      (ae_of_all _ fun p => closedPositivePath_positive _ _ _ p t (Fin.last k))
  exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
    (isOpen_lt continuous_const ((continuous_apply (Fin.last k)).comp continuous_subtype_val)).measurableSet).mpr hpos

/-- If an exact-mass boundary state has a zero in position `k`, the last
coordinate in its rank-`k+1` orbital projection vanishes almost surely. -/
theorem ae_glPositiveOrbitalBoundaryLink_last_eq_zero (v : UpsilonPlus) (k : ℕ)
    (hMass : (∑' i, v.val.1 i) = v.val.2) (hz : v.val.1 k = 0) :
    ∀ᵐ w ∂glPositiveOrbitalBoundaryLink k v, w.val (Fin.last k) = 0 := by
  have ht := glPositiveFiniteOrbitalLaw_tendsto (positiveApproximation v) v
    (tendsto_positiveApproximation v) k
  let B : Set (WPlus (k + 1)) := {w | w.val (Fin.last k) = 0}
  have hB : IsClosed B :=
    isClosed_eq ((continuous_apply (Fin.last k)).comp continuous_subtype_val) continuous_const
  have hb (m : ℕ) : (glPositiveFiniteOrbitalLaw k m (positiveApproximation v (k + m)) :
      Measure (WPlus (k + 1))) B = 1 := by
    apply (mem_ae_iff_prob_eq_one hB.measurableSet).mp
    have hz' := positiveApproximation_coordinate_eq_zero_of_exactMass v hMass k hz
      (Fin.castLE (by omega : k + 1 ≤ k + m + 1) (Fin.last k)) (by simp)
    filter_upwards [ae_positiveDownRowKernel_bounds k 0 m _ ((positiveApproximation v (k + m)).property.2)] with w hw
    exact le_antisymm ((hw (Fin.last k)).2.trans_eq hz') (w.property.2 _)
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hB
  simp only [hb, limsup_const] at hp
  exact (mem_ae_iff_prob_eq_one hB.measurableSet).mpr (le_antisymm (prob_le_one) hp)

/-- The identity-start GL boundary law has every coordinate positive at
each prescribed positive deterministic time. The argument projects to a
finite orbital corner and uses exact positive-time mass on the boundary. -/
theorem glBoundaryPathFamily_expNegCoordinates_ae_coordinate_pos
    (θ : ℝ) (t : Time) (ht : 0 < t) (k : ℕ) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ expNegCoordinates : Measure (Path UpsilonPlus)),
      0 < (p t).val.1 k := by
  have hproj : ∀ᵐ v ∂glPositiveBoundaryKernel θ t expNegCoordinates,
      ∀ᵐ w ∂glPositiveOrbitalBoundaryLink k v, 0 < w.val (Fin.last k) := by
    apply Kernel.ae_ae_of_ae_comp
    rw [glPositiveBoundaryKernel_intertwines, Kernel.comp_apply,
      glPositiveOrbitalBoundaryLink_expNegCoordinates, Measure.dirac_bind]
    · exact ae_closedGLTransitionKernel_identity_positive θ t k
    · exact (closedGLTransitionKernel θ t).measurable
  have hpath : ∀ᵐ p ∂(glBoundaryPathFamily θ expNegCoordinates : Measure (Path UpsilonPlus)),
      ∀ᵐ w ∂glPositiveOrbitalBoundaryLink k (p t), 0 < w.val (Fin.last k) := by
    have he := congrArg ProbabilityMeasure.toMeasure (glBoundaryPathFamily_fixedTime θ expNegCoordinates t)
    change (evaluationLaw (glBoundaryPathFamily θ expNegCoordinates) t : Measure UpsilonPlus) =
      glPositiveBoundaryKernel θ t expNegCoordinates at he
    rw [← he] at hproj
    change ∀ᵐ v ∂((glBoundaryPathFamily θ expNegCoordinates).map (fun p => p t) : Measure UpsilonPlus),
      ∀ᵐ w ∂glPositiveOrbitalBoundaryLink k v, 0 < w.val (Fin.last k) at hproj
    rw [ProbabilityMeasure.toMeasure_map] at hproj
    exact ae_of_ae_map (ContinuousMap.measurable_eval t).aemeasurable hproj
  filter_upwards [hpath, glBoundaryPathFamily_ae_sum_particles_eq_trace θ expNegCoordinates] with p hp hmass
  by_contra hn
  have hz : (p t).val.1 k = 0 := le_antisymm (le_of_not_gt hn) ((p t).property.1.2 k)
  have hzero := ae_glPositiveOrbitalBoundaryLink_last_eq_zero (p t) k (hmass t ht) hz
  obtain ⟨w, hw, hw0⟩ := (hp.and hzero).exists
  exact (ne_of_gt hw) hw0

end LaguerrePolyaEvolutions
