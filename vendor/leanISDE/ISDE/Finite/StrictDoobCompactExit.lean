import ISDE.Finite.StrictDoobTestMartingale
import ISDE.Finite.StrictDoobLogCoordinates
import ISDE.Finite.FiniteParticleLawUniqueness
import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import LaguerreEvolution.Internal.ClosedExitClockControl
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Exact raw compact exits for the strict weighted paths. The countable
event replaces the raw indicator only up to a null set in the original
filtration. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

section ExitMeasurability

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {μ : Measure Ξ}

private noncomputable def strictClosedExitDetection (q : ℝ≥0 → Ξ → ℝ) (T r : ℝ≥0) : Set Ξ := by
  classical
  exact if r ≤ T then
    ⋃ a : ℚ, if (0:ℝ) ≤ (a:ℝ) ∧ (a:ℝ) < (r:ℝ) then closedPrefixEvent q (a:ℝ).toNNReal else ∅
    else univ

private theorem measurableSet_strictClosedExitDetection (ℱ : Filtration ℝ≥0 mΞ)
    (q : ℝ≥0 → Ξ → ℝ) (hqa : StronglyAdapted ℱ q) (T r : ℝ≥0) :
    MeasurableSet[ℱ r] (strictClosedExitDetection q T r) := by
  classical
  let : MeasurableSpace Ξ := ℱ r
  unfold strictClosedExitDetection
  split_ifs with h
  · apply MeasurableSet.iUnion
    intro a
    split_ifs with ha
    · have hf : (a:ℝ).toNNReal ≤ r := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal _ ha.1]
        exact ha.2.le
      exact (ℱ.mono hf) _ (closedPrefixEvent_measurable ℱ q hqa _)
    · exact MeasurableSet.empty
  · exact MeasurableSet.univ

private theorem mem_strictClosedExitDetection_iff (q : ℝ≥0 → Ξ → ℝ) (T r : ℝ≥0)
    (w : Ξ) (hw : Continuous (fun u => q u w)) :
    w ∈ strictClosedExitDetection q T r ↔ boundedClosedExitTime q T w < r := by
  classical
  unfold strictClosedExitDetection
  split_ifs with h
  · rw [mem_iUnion]
    constructor
    · rintro ⟨a,ha⟩
      split_ifs at ha with hac
      · have har : (a:ℝ).toNNReal < r := by
          apply NNReal.coe_lt_coe.mp
          rw [Real.coe_toNNReal _ hac.1]
          exact hac.2
        exact ((boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous q T _ (har.trans_le h) w hw).mpr ha).trans_lt har
      · exact ha.elim
    · intro hτ
      obtain ⟨a,ha,har⟩ := exists_rat_btwn (show (boundedClosedExitTime q T w:ℝ) < (r:ℝ) from hτ)
      have ha0 : 0 ≤ (a:ℝ) := (boundedClosedExitTime q T w).coe_nonneg.trans ha.le
      have har' : (a:ℝ).toNNReal < r := by
        apply NNReal.coe_lt_coe.mp
        rwa [Real.coe_toNNReal _ ha0]
      refine ⟨a, ?_⟩
      rw [ite_eq_left ⟨ha0,har⟩]
      apply (boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous q T _ (har'.trans_le h) w hw).mp
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ ha0]
      exact ha.le
  · exact iff_of_true (mem_univ _) ((boundedClosedExitTime_le q T w).trans_lt (lt_of_not_ge h))

/-- At fixed time, the raw event that a bounded exit has occurred strictly
earlier agrees almost surely with an event in the given filtration. -/
theorem ae_eq_boundedClosedExitTime_lt_measurableSet (ℱ : Filtration ℝ≥0 mΞ)
    (q : ℝ≥0 → Ξ → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ w ∂μ, Continuous (fun u => q u w)) (T r : ℝ≥0) :
    ∃ A : Set Ξ, MeasurableSet[ℱ r] A ∧
      ∀ᵐ w ∂μ, boundedClosedExitTime q T w < r ↔ w ∈ A :=
  ⟨strictClosedExitDetection q T r, measurableSet_strictClosedExitDetection ℱ q hqa T r,
    hqc.mono fun w hw => (mem_strictClosedExitDetection_iff q T r w hw).symm⟩

/-- The raw exit is measurable up to a null set, by the checked prefix grids.
The original sample function is retained in the conclusion. -/
theorem aemeasurable_boundedClosedExitTime (ℱ : Filtration ℝ≥0 mΞ)
    (q : ℝ≥0 → Ξ → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ w ∂μ, Continuous (fun u => q u w)) (T : ℝ≥0) :
    AEMeasurable (boundedClosedExitTime q T) μ := by
  apply aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun k => prefixGridExitTime q T k)
  · intro k
    have hm := ((prefixGridExitTime_measurable ℱ q hqa T k).mono (ℱ.le T) le_rfl).untopA.aemeasurable (μ := μ)
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hm
  · exact hqc.mono fun w hw => prefixGridExitTime_tendsto q T w hw

open Classical in
/-- An indicator of survival to the fixed time multiplies a test without
changing its almost-everywhere measurability in the original filtration. -/
theorem aestronglyMeasurable_ite_le_boundedClosedExitTime
    {E : Type*} [TopologicalSpace E] [Zero E]
    (ℱ : Filtration ℝ≥0 mΞ) (q : ℝ≥0 → Ξ → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ w ∂μ, Continuous (fun u => q u w)) (T r : ℝ≥0)
    {H : Ξ → E} (hH : AEStronglyMeasurable[ℱ r] H μ) :
    AEStronglyMeasurable[ℱ r] (fun w => if r ≤ boundedClosedExitTime q T w then H w else 0) μ := by
  obtain ⟨A,hAm,hA⟩ := ae_eq_boundedClosedExitTime_lt_measurableSet ℱ q hqa hqc T r
  refine ⟨Aᶜ.indicator (hH.mk H), hH.stronglyMeasurable_mk.indicator hAm.compl, ?_⟩
  filter_upwards [hA, hH.ae_eq_mk] with w hw hHw
  by_cases ht : r ≤ boundedClosedExitTime q T w
  · have hm : w ∈ Aᶜ := fun ha => (not_lt_of_ge ht) (hw.mpr ha)
    rw [ite_eq_left ht, indicator_of_mem hm, hHw]
  · have hm : w ∉ Aᶜ := by
      intro h
      exact h (hw.mp (lt_of_not_ge ht))
    rw [ite_eq_right ht, indicator_of_notMem hm]

end ExitMeasurability

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Distance to the complement of an exhaustion interior. An empty
complement gives constant one, including the trivial rank. -/
noncomputable def strictInteriorSensor (N n : ℕ) (z : Fin N → ℝ) : ℝ := by
  classical
  exact if (strictInterior N n)ᶜ.Nonempty then Metric.infDist z (strictInterior N n)ᶜ else 1

theorem continuous_strictInteriorSensor (N n : ℕ) : Continuous (strictInteriorSensor N n) := by
  classical
  unfold strictInteriorSensor
  split_ifs
  · exact Metric.continuous_infDist_pt _
  · exact continuous_const

theorem strictInteriorSensor_pos_iff (N n : ℕ) (z : Fin N → ℝ) :
    0 < strictInteriorSensor N n z ↔ z ∈ strictInterior N n := by
  classical
  unfold strictInteriorSensor
  split_ifs with hn
  · exact ((isOpen_strictInterior N n).isClosed_compl.notMem_iff_infDist_pos hn).symm.trans
      (by simp)
  · have hE : (strictInterior N n)ᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hz : z ∈ strictInterior N n := by
      by_contra h
      have hc : z ∈ (strictInterior N n)ᶜ := h
      rw [hE] at hc
      exact hc.elim
    exact iff_of_true zero_lt_one hz

/-- At level n in the compact exhaustion, its distance sensor observes
the original weighted row, capped at the horizon. -/
noncomputable def strictDoobCompactSensor (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) (w : Fin N → Ω) : ℝ :=
  strictInteriorSensor N n (strictDoobCappedRow D η x T t w)

omit [IsProbabilityMeasure P] in
theorem stronglyAdapted_strictDoobCompactSensor (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (n : ℕ) :
    StronglyAdapted (strictDoobCappedFiltration D N T) (strictDoobCompactSensor D η x T n) :=
  fun t => (continuous_strictInteriorSensor N n).comp_stronglyMeasurable
    ((measurable_independentAffineProcess_natural D _ x.val (min t T)).stronglyMeasurable)

theorem ae_continuous_strictDoobCompactSensor (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T,
      Continuous (fun t => strictDoobCompactSensor D η x T n t w) :=
  (ae_strictDoobCappedRow D η x T).mono fun _ hw => (continuous_strictInteriorSensor N n).comp hw.1

/-- The raw closed exit used for compact localization. -/
noncomputable def strictDoobCompactExit (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (n : ℕ) (w : Fin N → Ω) : ℝ≥0 :=
  boundedClosedExitTime (strictDoobCompactSensor D η x T n) T w

/-- A path starting in the exhaustion interior stays in its corresponding
compact set through the raw exit, including the endpoint. -/
theorem ae_strictDoobCappedRow_mem_strictCompact_through_exit (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (n : ℕ)
    (hx : x.val ∈ strictInterior N n) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T,
      ∀ t ≤ strictDoobCompactExit D η x T n w, strictDoobCappedRow D η x T t w ∈ strictCompact N n := by
  filter_upwards [ae_strictDoobCappedRow D η x T] with w hw
  let X (t : ℝ≥0) := strictDoobCappedRow D η x T t w
  let τ := strictDoobCompactExit D η x T n w
  have hBefore (t : ℝ≥0) (ht : t < τ) : X t ∈ strictCompact N n :=
    strictInterior_subset N n ((strictInteriorSensor_pos_iff N n _).mp
      (boundedClosedExitTime_before (strictDoobCompactSensor D η x T n) T w t ht))
  have hEnd : X τ ∈ strictCompact N n := by
    rcases eq_zero_or_pos τ with h0 | hpos
    · rw [h0, show X 0 = x.val from hw.2.1]
      exact strictInterior_subset N n hx
    · have hS : closure (Iio τ) ⊆ X ⁻¹' strictCompact N n :=
        closure_minimal hBefore ((isCompact_strictCompact N n).isClosed.preimage hw.1)
      have hz : τ ∈ closure (Iio τ) := by
        rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0,hpos⟩)]
        exact mem_Iic.mpr le_rfl
      exact hS hz
  intro t ht
  rcases lt_or_eq_of_le ht with hlt | he
  · exact hBefore t hlt
  · exact he ▸ hEnd

/-- A single full-measure event gives eventual equality of all exhaustion
exits with the deterministic horizon for each individual continuous path. -/
theorem ae_eventually_strictDoobCompactExit_eq (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T,
      ∀ᶠ n : ℕ in atTop, strictDoobCompactExit D η x T n w = T := by
  filter_upwards [ae_strictDoobCappedRow D η x T] with w hw
  let X (t : ℝ≥0) := strictDoobCappedRow D η x T t w
  let K := X '' Icc (0:ℝ≥0) T
  have hK : IsCompact K := isCompact_Icc.image hw.1
  have hKU : K ⊆ strictPositiveFiniteChamber N := by
    rintro _ ⟨u,_,rfl⟩
    exact hw.2.2 u
  filter_upwards [eventually_subset_strictInterior hK hKU] with n hn
  have hE : {s | s ≤ T ∧ strictDoobCompactSensor D η x T n s w ≤ 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu,huq⟩
    exact (not_le_of_gt ((strictInteriorSensor_pos_iff N n _).mpr
      (hn ⟨u,⟨zero_le,hu⟩,rfl⟩))) huq
  simp [strictDoobCompactExit, boundedClosedExitTime, hE]

/-- The compact test martingale is bounded on its whole stopped time axis,
on a single event of full transformed measure. -/
theorem ae_bounded_strictDoobCompactTestProcess (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f)
    (hU : tsupport f ⊆ strictPositiveFiniteChamber N) :
    ∃ C : ℝ, ∀ᵐ w ∂strictDoobHorizonLaw D η x T, ∀ t,
      ‖strictDoobCompactTestProcess D η x T f t w‖ ≤ C := by
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  let L := unscaledInteractingGenerator η f
  have hLc : Continuous L := continuous_unscaledInteractingGenerator_of_tsupport_subset η hf hU
  have hLK : HasCompactSupport L := hK.of_isClosed_subset (isClosed_tsupport L)
    (tsupport_unscaledInteractingGenerator_subset η f)
  obtain ⟨Cf,hCf⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨CL,hCL⟩ := exists_nnreal_bound_of_compactSupport hLc hLK
  refine ⟨(Cf:ℝ) + (CL:ℝ)*(T:ℝ), ?_⟩
  filter_upwards [ae_strictDoobCompactTestProcess_spec D η x T hf hU] with w hw t
  let s := min t T
  have hI : ‖∫ r in Ioc (0:ℝ) (s:ℝ), L (X r.toNNReal w)‖ ≤ (CL:ℝ) * (T:ℝ) := by
    rw [← intervalIntegral.integral_of_le s.coe_nonneg]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (s:ℝ)) (C := (CL:ℝ)) (f := fun r => L (X r.toNNReal w)) (fun r _ => hCL _)
    have hs : (s:ℝ) ≤ (T:ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
    rw [sub_zero, abs_of_nonneg s.coe_nonneg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs CL.coe_nonneg)
  rw [hw.2 t]
  exact (norm_sub_le _ _).trans (add_le_add (hCf _) hI)

end ISDE.Finite
