import LaguerrePolyaEvolutions.AhnFiniteRankApproximation
import GLNSpde.Entire.GLPositiveTimeMass
import GLNSpde.Finite.ZeroTailAbsorption
import Mathlib.Topology.Maps.Proper.Basic

/-! A zero particle at an exact-mass positive GL state remains zero. The
strong Markov property upgrades fixed-time positivity to positivity on the
whole strictly positive time axis. -/

noncomputable section

open Filter GLNSpde GLNSpde.Draft MeasureTheory ProbabilityTheory Set
open LaguerreGeneral.Internal (upwardTimeGrid upwardTimeGrid_tendsto)
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace LaguerrePolyaEvolutions

private theorem continuous_enhanced_particle (k : ℕ) :
    Continuous (fun x : UpsilonPlus => x.val.1 k) :=
  (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)

private theorem isClosed_zeroCoordinatePaths (k : ℕ) :
    IsClosed {p : Path UpsilonPlus | ∀ t : Time, (p t).val.1 k = 0} := by
  rw [show {p : Path UpsilonPlus | ∀ t : Time, (p t).val.1 k = 0} =
    ⋂ t : Time, {p : Path UpsilonPlus | (p t).val.1 k = 0} by ext p; simp]
  exact isClosed_iInter fun t =>
    isClosed_eq ((continuous_enhanced_particle k).comp (continuous_eval_const t))
      continuous_const

private theorem finiteApproximation_ae_coordinate_absorbing (θ : ℝ) (v : UpsilonPlus)
    (hMass : (∑' j, v.val.1 j) = v.val.2) (k : ℕ) (hk : v.val.1 k = 0) (n : ℕ) :
    ∀ᵐ p ∂(glFiniteEnhancedLaw (closedGLFiniteLaw θ (positiveApproximation v n)) :
      Measure (Path UpsilonPlus)), ∀ t : Time, (p t).val.1 k = 0 := by
  let x := positiveApproximation v n
  let μ := closedGLFiniteLaw θ x
  change ∀ᵐ p ∂(μ : Measure (Path (WPlus (n + 1)))).map glFiniteEnhancedPath,
    ∀ t : Time, (p t).val.1 k = 0
  apply (ae_map_iff continuous_glFiniteEnhancedPath.measurable.aemeasurable
    (isClosed_zeroCoordinatePaths k).measurableSet).mpr
  filter_upwards [finiteGL_zero_tail_absorbing θ μ x (closedGLFiniteLaw_start θ x)
    (closedGLFiniteLaw_solvesSDE θ x) k
    (fun i hi => positiveApproximation_coordinate_eq_zero_of_exactMass v hMass k hk i hi)] with p hp t
  change zeroPad (scaledRow (p t).val) k = 0
  by_cases h : k < n + 1
  · simp [zeroPad, h, scaledRow, hp t ⟨k, h⟩ le_rfl]
  · simp [zeroPad, h]

private theorem tendsto_glBoundaryPathFamily_approximation (θ : ℝ) (v : UpsilonPlus) :
    Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (positiveApproximation v n)))
      atTop (𝓝 (glBoundaryPathFamily θ v)) := by
  obtain ⟨ν, hν, hlim⟩ := (glBoundaryPathFamily_spec θ).2 v (positiveApproximation v)
    (tendsto_positiveApproximation v)
  exact hlim.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hν n)

/-- An exact-mass starting state with a zero particle has that particle
identically zero under the boundary law. -/
theorem glBoundaryPathFamily_coordinate_absorbing_exactMass (θ : ℝ) (v : UpsilonPlus)
    (hMass : (∑' j, v.val.1 j) = v.val.2) (k : ℕ) (hk : v.val.1 k = 0) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      ∀ t : Time, (p t).val.1 k = 0 := by
  let A : Set (Path UpsilonPlus) := {p | ∀ t : Time, (p t).val.1 k = 0}
  have hA : IsClosed A := isClosed_zeroCoordinatePaths k
  have hfinite (n : ℕ) : (glFiniteEnhancedLaw (closedGLFiniteLaw θ (positiveApproximation v n)) :
      Measure (Path UpsilonPlus)) A = 1 :=
    by
      simpa only [measure_univ] using (ae_mem_iff_measure_eq hA.measurableSet.nullMeasurableSet).mp
        (finiteApproximation_ae_coordinate_absorbing θ v hMass k hk n)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_glBoundaryPathFamily_approximation θ v) hA
  have hμ : 1 ≤ (glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)) A := by
    simpa only [hfinite, limsup_const] using hlim
  exact (ae_mem_iff_measure_eq hA.measurableSet.nullMeasurableSet).mpr
    ((le_antisymm prob_le_one hμ).trans measure_univ.symm)

private theorem glBoundaryPathFamily_markov (θ : ℝ) (v : UpsilonPlus) :
    isMarkovLaw (glPositiveBoundaryKernel θ) (glBoundaryPathFamily θ v) :=
  glFiniteEnhancedWeakLimit_isMarkov θ (positiveApproximation v) v (tendsto_positiveApproximation v)
    _ (tendsto_glBoundaryPathFamily_approximation θ v)

attribute [local irreducible] glPositiveBoundaryKernel in
/-- The GL boundary law is strong Markov with the explicit boundary kernel
and its raw canonical filtration. -/
theorem glBoundaryPathFamily_strongMarkov_kernel (θ : ℝ) (v : UpsilonPlus) :
    isStrongMarkovLaw (glPositiveBoundaryKernel θ) (glBoundaryPathFamily θ v) := by
  apply isStrongMarkovLaw_of_isMarkovLaw (glBoundaryPathFamily_markov θ v)
    (glPositiveBoundaryKernel_markov θ)
  intro u f
  have hK : Continuous (fun x : UpsilonPlus => (glPositiveBoundaryKernel θ u x).toProbabilityMeasure) :=
    (glPositiveBoundaryKernel_joint θ).comp (continuous_const.prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hK

private def coordinateZeroClock (k : ℕ) (ε T : Time) (p : Path UpsilonPlus) : Time :=
  sInf (insert T (Icc ε T ∩ {r | (p r).val.1 k = 0}))

private theorem coordinateZeroClock_isLeast (k : ℕ) (ε T : Time) (p : Path UpsilonPlus) :
    IsLeast (insert T (Icc ε T ∩ {r | (p r).val.1 k = 0}))
      (coordinateZeroClock k ε T p) :=
  ((isCompact_Icc.inter_right (isClosed_eq ((continuous_enhanced_particle k).comp p.continuous)
    continuous_const)).insert T).isLeast_sInf (insert_nonempty _ _)

private theorem coordinateZeroClock_le (k : ℕ) (ε T : Time) (p : Path UpsilonPlus) :
    coordinateZeroClock k ε T p ≤ T :=
  (coordinateZeroClock_isLeast k ε T p).2 (mem_insert _ _)

private theorem coordinateZeroClock_lower (k : ℕ) {ε T : Time} (hεT : ε ≤ T) (p : Path UpsilonPlus) :
    ε ≤ coordinateZeroClock k ε T p := by
  rcases mem_insert_iff.mp (coordinateZeroClock_isLeast k ε T p).1 with he | hi
  · exact hεT.trans_eq he.symm
  · exact hi.1.1

private theorem coordinateZeroClock_hits (k : ℕ) {ε T r : Time} (p : Path UpsilonPlus)
    (hr : r ∈ Icc ε T) (hzero : (p r).val.1 k = 0) : (p (coordinateZeroClock k ε T p)).val.1 k = 0 := by
  have hleast := coordinateZeroClock_isLeast k ε T p
  rcases mem_insert_iff.mp hleast.1 with he | hi
  · have hrT : r = T := le_antisymm hr.2 (he ▸ hleast.2 (mem_insert_of_mem _ ⟨hr, hzero⟩))
    rw [he, ← hrT]
    exact hzero
  · exact hi.2

private theorem coordinateZeroClock_le_iff (k : ℕ) (ε : Time) {s T : Time} (hs : s < T)
    (p : Path UpsilonPlus) : coordinateZeroClock k ε T p ≤ s ↔
      ∃ r ∈ Icc ε s, (p r).val.1 k = 0 := by
  have hleast := coordinateZeroClock_isLeast k ε T p
  constructor
  · intro hz
    have hhit := (mem_insert_iff.mp hleast.1).resolve_left (ne_of_lt (hz.trans_lt hs))
    exact ⟨_, ⟨hhit.1.1, hz⟩, hhit.2⟩
  · rintro ⟨r, hr, hzero⟩
    exact (hleast.2 (mem_insert_of_mem _ ⟨⟨hr.1, hr.2.trans hs.le⟩, hzero⟩)).trans hr.2

private theorem coordinateZero_prefix_event_measurable (k : ℕ) (ε s : Time) :
    MeasurableSet[pathFiltration s] {p : Path UpsilonPlus | ∃ r ∈ Icc ε s, (p r).val.1 k = 0} := by
  let I := Icc ε s
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (Iic s) := isCompact_iff_compactSpace.mp (by rw [← Icc_bot]; exact isCompact_Icc)
  let e (r : I) : Iic s := ⟨r.val, r.property.2⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let Z : Set (I × C(Iic s, UpsilonPlus)) := {q | (q.2 (e q.1)).val.1 k = 0}
  have hZ : IsClosed Z :=
    isClosed_eq ((continuous_enhanced_particle k).comp
      (continuous_eval.comp (continuous_snd.prodMk (he.comp continuous_fst)))) continuous_const
  have hM : Measurable[pathFiltration s] (pathPrefix (S := UpsilonPlus) s) := by
    rw [pathFiltration_eq_comap_pathPrefix]
    exact comap_measurable _
  have hEq : {p : Path UpsilonPlus | ∃ r ∈ Icc ε s, (p r).val.1 k = 0} =
      (pathPrefix (S := UpsilonPlus) s) ⁻¹' (Prod.snd '' Z) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨r, hr, hz⟩
      exact ⟨(⟨r, hr⟩, pathPrefix s p), hz, rfl⟩
    · rintro ⟨⟨r, q⟩, hz, hq⟩
      change q = pathPrefix s p at hq
      subst q
      exact ⟨r.val, r.property, hz⟩
  rw [hEq]
  exact hM (isClosedMap_snd_of_compactSpace Z hZ).measurableSet

private theorem isStoppingTime_coordinateZeroClock (k : ℕ) (ε T : Time) :
    IsStoppingTime pathFiltration (fun p : Path UpsilonPlus => (coordinateZeroClock k ε T p : WithTop Time)) := by
  intro s
  by_cases hs : s < T
  · have hEq : {p : Path UpsilonPlus | (coordinateZeroClock k ε T p : WithTop Time) ≤ s} =
        {p : Path UpsilonPlus | ∃ r ∈ Icc ε s, (p r).val.1 k = 0} := by
      ext p
      exact WithTop.coe_le_coe.trans (coordinateZeroClock_le_iff k ε hs p)
    rw [hEq]
    exact coordinateZero_prefix_event_measurable k ε s
  · have hEq : {p : Path UpsilonPlus | (coordinateZeroClock k ε T p : WithTop Time) ≤ s} = univ := by
      apply eq_univ_of_forall
      exact fun p => WithTop.coe_le_coe.mpr ((coordinateZeroClock_le k ε T p).trans (le_of_not_gt hs))
    rw [hEq]
    exact MeasurableSet.univ

private def coordinateTest (k : ℕ) (x : UpsilonPlus) : ℝ := min (x.val.1 k) 1

private theorem continuous_coordinateTest (k : ℕ) : Continuous (coordinateTest k) :=
  (continuous_enhanced_particle k).min continuous_const

private theorem coordinateTest_nonneg (k : ℕ) (x : UpsilonPlus) : 0 ≤ coordinateTest k x :=
  le_min (x.property.1.2 k) zero_le_one

private theorem abs_coordinateTest_le_one (k : ℕ) (x : UpsilonPlus) : |coordinateTest k x| ≤ 1 := by
  rw [abs_of_nonneg (coordinateTest_nonneg k x)]
  exact min_le_right _ _

private theorem coordinateTest_eq_zero_iff (k : ℕ) (x : UpsilonPlus) : coordinateTest k x = 0 ↔ x.val.1 k = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp : 0 < x.val.1 k := lt_of_le_of_ne (x.property.1.2 k) (Ne.symm hn)
    exact (ne_of_gt (lt_min hp zero_lt_one)) h
  · intro h
    simp [coordinateTest, h]

private theorem integral_coordinateTest_boundaryKernel_eq_zero (θ : ℝ) (v : UpsilonPlus)
    (hMass : (∑' j, v.val.1 j) = v.val.2) (k : ℕ) (hk : v.val.1 k = 0) (u : Time) :
    (∫ w, coordinateTest k w ∂glPositiveBoundaryKernel θ u v) = 0 := by
  let P : Measure (Path UpsilonPlus) := glBoundaryPathFamily θ v
  have hF : (fun p : Path UpsilonPlus => coordinateTest k (p u)) =ᵐ[P] 0 := by
    filter_upwards [glBoundaryPathFamily_coordinate_absorbing_exactMass θ v hMass k hk] with p hp
    exact (coordinateTest_eq_zero_iff k (p u)).mpr (hp u)
  have hM := glBoundaryPathFamily_markov θ v 0 u (coordinateTest k)
    (continuous_coordinateTest k).measurable ⟨1, abs_coordinateTest_le_one k⟩
  simp only [zero_add] at hM
  have hCE : condExp (pathFiltration 0) P (fun p : Path UpsilonPlus => coordinateTest k (p u)) =ᵐ[P] 0 := by
    simpa only [condExp_zero] using condExp_congr_ae (m := pathFiltration 0) hF
  have hs : startsAt (glBoundaryPathFamily θ v) v := (glBoundaryPathFamily_spec θ).1.1 v
  obtain ⟨p, hp, hstart⟩ := (hM.symm.trans hCE |>.and hs).exists
  simpa only [hstart, Pi.zero_apply] using hp

/-- A particle which has reached zero at a positive stopping time remains zero
thereafter, simultaneously at every future time. -/
theorem glBoundaryPathFamily_ae_coordinate_absorbed_after_stop (θ : ℝ) (v : UpsilonPlus)
    (k : ℕ) (ρ : Path UpsilonPlus → Time)
    (hρ : IsStoppingTime pathFiltration (fun p => (ρ p : WithTop Time))) (hρpos : ∀ p, 0 < ρ p) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      (p (ρ p)).val.1 k = 0 → ∀ u : Time, (p (ρ p + u)).val.1 k = 0 := by
  let P : Measure (Path UpsilonPlus) := glBoundaryPathFamily θ v
  let A : Set (Path UpsilonPlus) := {p | (p (ρ p)).val.1 k = 0}
  have ha : StronglyAdapted pathFiltration (fun t (p : Path UpsilonPlus) => p t) :=
    fun t => (pathFiltration_measurable_eval t t le_rfl).stronglyMeasurable
  have hStop : Measurable[hρ.measurableSpace] (fun p : Path UpsilonPlus => p (ρ p)) := by
    have he : stoppedValue (fun t (p : Path UpsilonPlus) => p t) (fun p => (ρ p : WithTop Time)) =
        fun p => p (ρ p) := by
      funext p
      simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [← he]
    exact measurable_stoppedValue (ha.isStronglyProgressive_of_continuous (fun p => p.continuous)) hρ
  have hA : MeasurableSet[hρ.measurableSpace] A :=
    ((continuous_enhanced_particle k).measurable.comp hStop) (measurableSet_singleton 0)
  have hAm : MeasurableSet A := hρ.measurableSpace_le A hA
  have hFuture (u : Time) : ∀ᵐ p ∂P, (p (ρ p)).val.1 k = 0 → (p (ρ p + u)).val.1 k = 0 := by
    let F (p : Path UpsilonPlus) := coordinateTest k (p (ρ p + u))
    have hmρ : Measurable ρ := by
      simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hρ.measurable'.untopA
    have hF : Measurable F := (continuous_coordinateTest k).measurable.comp
      (continuous_eval.measurable.comp (measurable_id.prodMk (hmρ.add_const u)))
    have hFI : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using abs_coordinateTest_le_one k (p (ρ p + u)))
    have hFin : ∀ᵐ p ∂P, (ρ p : WithTop Time) ≠ ⊤ := ae_of_all _ fun _ => WithTop.coe_ne_top
    have hM := glBoundaryPathFamily_strongMarkov_kernel θ v _ hρ hFin u (coordinateTest k)
      (continuous_coordinateTest k).measurable ⟨1, abs_coordinateTest_le_one k⟩
    have hM' : condExp hρ.measurableSpace P F =ᵐ[P]
        fun p => ∫ w, coordinateTest k w ∂glPositiveBoundaryKernel θ u (p (ρ p)) := by
      simpa only [F, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hM
    have hG : (fun p => ∫ w, coordinateTest k w ∂glPositiveBoundaryKernel θ u (p (ρ p))) =ᵐ[P.restrict A] 0 := by
      apply (ae_restrict_iff' hAm).mpr
      filter_upwards [glBoundaryPathFamily_ae_sum_particles_eq_trace θ v] with p hp hpA
      exact integral_coordinateTest_boundaryKernel_eq_zero θ (p (ρ p)) (hp (ρ p) (hρpos p)) k hpA u
    have hI : (∫ p in A, F p ∂P) = 0 := by
      rw [← setIntegral_condExp hρ.measurableSpace_le hFI hA]
      have hC : condExp hρ.measurableSpace P F =ᵐ[P.restrict A] 0 := by
        filter_upwards [ae_restrict_of_ae hM', hG] with p hp hq
        exact hp.trans hq
      simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hC
    have hFn : 0 ≤ F := fun p => coordinateTest_nonneg k (p (ρ p + u))
    have hFI' : Integrable F (P.restrict A) := hFI.integrableOn
    have hZero := (integral_eq_zero_iff_of_nonneg hFn hFI').mp hI
    exact ((ae_restrict_iff' hAm).mp hZero).mono fun p hp hpA =>
      (coordinateTest_eq_zero_iff k (p (ρ p + u))).mp (hp hpA)
  have hGrid : ∀ᵐ p ∂P, ∀ (n j : ℕ), (p (ρ p)).val.1 k = 0 →
      (p (ρ p + (j : Time) / ((n : Time) + 1))).val.1 k = 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => hFuture ((j : Time) / ((n : Time) + 1))
  filter_upwards [hGrid] with p hp hzero u
  have hc : Continuous (fun q : Time => (p (ρ p + q)).val.1 k) :=
    (continuous_enhanced_particle k).comp (p.continuous.comp (continuous_const.add continuous_id))
  have hzu (n : ℕ) : (p (ρ p + upwardTimeGrid n u)).val.1 k = 0 :=
    hp n (Nat.ceil (((n : Time) + 1) * u)) hzero
  exact tendsto_nhds_unique ((hc.tendsto u).comp (upwardTimeGrid_tendsto u))
    (tendsto_const_nhds.congr (fun n => (hzu n).symm))

/-- Fixed-time positivity of all GL particles implies one event on which all
particles are positive at every strictly positive time. -/
theorem glBoundaryPathFamily_ae_coordinates_pos_of_fixedTime (θ : ℝ) (v : UpsilonPlus)
    (hFixed : ∀ (t : Time), 0 < t → ∀ (k : ℕ),
      ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)), 0 < (p t).val.1 k) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      ∀ t > 0, ∀ k : ℕ, 0 < (p t).val.1 k := by
  let P : Measure (Path UpsilonPlus) := glBoundaryPathFamily θ v
  let T (n : ℕ) : Time := (n : Time) + 1
  let ε (n : ℕ) : Time := 1 / T n
  have hT (n : ℕ) : 1 ≤ T n := le_add_of_nonneg_left bot_le
  have hT0 (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT n)
  have hε (n : ℕ) : 0 < ε n := one_div_pos.mpr (hT0 n)
  have hεT (n : ℕ) : ε n ≤ T n := ((div_le_one (hT0 n)).mpr (hT n)).trans (hT n)
  have hWindow (n k : ℕ) : ∀ᵐ p ∂P, ∀ t ∈ Icc (ε n) (T n), 0 < (p t).val.1 k := by
    let ρ := coordinateZeroClock k (ε n) (T n)
    have hAbs := glBoundaryPathFamily_ae_coordinate_absorbed_after_stop θ v k ρ
      (isStoppingTime_coordinateZeroClock k (ε n) (T n))
      (fun p => (hε n).trans_le (coordinateZeroClock_lower k (hεT n) p))
    filter_upwards [hAbs, hFixed (T n) (hT0 n) k] with p hp htpos t ht
    apply lt_of_le_of_ne ((p t).property.1.2 k)
    intro hz
    have hhit := coordinateZeroClock_hits k p ht hz.symm
    have hzT := hp hhit (T n - ρ p)
    rw [add_tsub_cancel_of_le (coordinateZeroClock_le k (ε n) (T n) p)] at hzT
    exact (ne_of_gt htpos) hzT
  have hAll : ∀ᵐ p ∂P, ∀ n k : ℕ, ∀ t ∈ Icc (ε n) (T n), 0 < (p t).val.1 k :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => hWindow n k
  filter_upwards [hAll] with p hp t ht k
  obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
  have hnT : max t (1 / t) ≤ T n := hn.le.trans (le_add_of_nonneg_right bot_le)
  have hrec : 1 / t ≤ T n := (le_max_right _ _).trans hnT
  have hlo : ε n ≤ t := (div_le_iff₀ (hT0 n)).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ ht).mp hrec)
  exact hp n k t ⟨hlo, (le_max_left _ _).trans hnT⟩

end LaguerrePolyaEvolutions
