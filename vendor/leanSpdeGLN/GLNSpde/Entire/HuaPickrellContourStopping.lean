import GLNSpde.Entire.GLResidual
import LaguerreEvolution.Internal.JacobiClosedGapExit
import Mathlib.Topology.ContinuousMap.Compact

/-! A canonical bounded localization for fixed contours in Proposition 1.8.
The clock is a stopping time in the raw entire-path filtration and preserves
both the positive contour floor and the upper bound through contact. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Metric
open scoped NNReal Topology

namespace GLNSpde

open Draft LaguerreGeneral.Internal

private abbrev Circle (c : ℂ) (r : ℝ) := sphere c |r|

private instance (c : ℂ) (r : ℝ) : CompactSpace (Circle c r) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere c |r|)

private instance (c : ℂ) (r : ℝ) : Nonempty (Circle c r) :=
  ⟨⟨circleMap c r 0, circleMap_mem_sphere' c r 0⟩⟩

private def contourRestrict (c : ℂ) (r : ℝ) (f : Entire) : C(Circle c r, ℂ) :=
  f.1.comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem continuous_contourRestrict (c : ℂ) (r : ℝ) :
    Continuous (contourRestrict c r) :=
  (ContinuousMap.uniformContinuous_comp_left
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Circle c r, ℂ))).continuous.comp
    continuous_subtype_val

private def normFloor {S : Type} [TopologicalSpace S] (f : C(S, ℂ)) : ℝ :=
  sInf (range fun z => ‖f z‖)

private theorem normFloor_le {S : Type} [TopologicalSpace S]
    (f : C(S, ℂ)) (z : S) : normFloor f ≤ ‖f z‖ :=
  csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg (f w)⟩ (mem_range_self z)

private theorem le_normFloor {S : Type} [TopologicalSpace S] [Nonempty S]
    (f : C(S, ℂ)) {a : ℝ} (h : ∀ z, a ≤ ‖f z‖) : a ≤ normFloor f :=
  le_csInf (range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem normFloor_sub_le {S : Type} [TopologicalSpace S] [CompactSpace S]
    [Nonempty S] (f g : C(S, ℂ)) : normFloor f - normFloor g ≤ ‖f - g‖ := by
  rw [sub_le_comm]
  apply le_normFloor
  intro z
  rw [sub_le_iff_le_add]
  calc
    normFloor f ≤ ‖f z‖ := normFloor_le f z
    _ ≤ ‖g z‖ + ‖f z - g z‖ := norm_le_insert' _ _
    _ ≤ ‖g z‖ + ‖f - g‖ := add_le_add_right ((f - g).norm_coe_le_norm z) _

private theorem continuous_normFloor {S : Type} [TopologicalSpace S] [CompactSpace S]
    [Nonempty S] : Continuous (normFloor : C(S, ℂ) → ℝ) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by linarith [normFloor_sub_le g f, norm_sub_rev g f], normFloor_sub_le f g⟩

/-- The minimum modulus of an entire function on the fixed circle. -/
def huaPickrellContourFloor (c : ℂ) (r : ℝ) (f : Entire) : ℝ :=
  normFloor (contourRestrict c r f)

/-- A single bound for the function and its first two spectral derivatives
on the fixed circle. -/
def huaPickrellContourCap (c : ℂ) (r : ℝ) (f : Entire) : ℝ :=
  max ‖contourRestrict c r f‖
    (max ‖contourRestrict c r (entireDeriv f)‖
      ‖contourRestrict c r (entireDeriv (entireDeriv f))‖)

theorem continuous_huaPickrellContourFloor (c : ℂ) (r : ℝ) :
    Continuous (huaPickrellContourFloor c r) :=
  continuous_normFloor.comp (continuous_contourRestrict c r)

theorem continuous_huaPickrellContourCap (c : ℂ) (r : ℝ) :
    Continuous (huaPickrellContourCap c r) := by
  unfold huaPickrellContourCap
  exact (continuous_contourRestrict c r).norm.max
    (((continuous_contourRestrict c r).comp continuous_entireDeriv).norm.max
      (((continuous_contourRestrict c r).comp
        (continuous_entireDeriv.comp continuous_entireDeriv)).norm))

theorem huaPickrellContourFloor_le {c : ℂ} {r : ℝ} (f : Entire)
    {z : ℂ} (hz : z ∈ sphere c |r|) : huaPickrellContourFloor c r f ≤ ‖f.1 z‖ :=
  normFloor_le (contourRestrict c r f) ⟨z, hz⟩

/-- Nonvanishing on the compact circle is equivalent to a positive floor. -/
theorem huaPickrellContourFloor_pos_iff {c : ℂ} {r : ℝ} (f : Entire) :
    0 < huaPickrellContourFloor c r f ↔ ∀ z ∈ sphere c |r|, f.1 z ≠ 0 := by
  refine ⟨fun h z hz => norm_pos_iff.mp (h.trans_le (huaPickrellContourFloor_le f hz)), ?_⟩
  intro h
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere c |r|).exists_isMinOn
    ⟨circleMap c r 0, circleMap_mem_sphere' c r 0⟩ f.1.continuous.norm.continuousOn
  have hFloor : ‖f.1 z‖ ≤ huaPickrellContourFloor c r f :=
    le_normFloor _ (fun w => (isMinOn_iff.mp hmin) w w.property)
  exact (norm_pos_iff.mpr (h z hz)).trans_le hFloor

theorem huaPickrellContourCap_bounds {c : ℂ} {r : ℝ} (f : Entire)
    {z : ℂ} (hz : z ∈ sphere c |r|) :
    ‖f.1 z‖ ≤ huaPickrellContourCap c r f ∧
    ‖deriv f.1 z‖ ≤ huaPickrellContourCap c r f ∧
    ‖deriv (deriv f.1) z‖ ≤ huaPickrellContourCap c r f := by
  let w : Circle c r := ⟨z, hz⟩
  refine ⟨((contourRestrict c r f).norm_coe_le_norm w).trans (le_max_left _ _), ?_, ?_⟩
  · exact ((contourRestrict c r (entireDeriv f)).norm_coe_le_norm w).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact ((contourRestrict c r (entireDeriv (entireDeriv f))).norm_coe_le_norm w).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The positive-margin region has minimum modulus above `δ` and all
three contour norms below `R`. -/
def huaPickrellContourMargin (c : ℂ) (r δ R : ℝ) (f : Entire) : ℝ :=
  min (huaPickrellContourFloor c r f - δ) (R - huaPickrellContourCap c r f)

theorem continuous_huaPickrellContourMargin (c : ℂ) (r δ R : ℝ) :
    Continuous (huaPickrellContourMargin c r δ R) :=
  ((continuous_huaPickrellContourFloor c r).sub continuous_const).min
    (continuous_const.sub (continuous_huaPickrellContourCap c r))

private theorem boundedClosedExitTime_le_iff_of_lt {Ω : Type} (f : Time → Ω → ℝ)
    {T u : Time} (hu : u < T) (ω : Ω) (hc : Continuous (fun s => f s ω)) :
    boundedClosedExitTime f T ω ≤ u ↔ ω ∈ closedPrefixEvent f u := by
  rw [closedPrefixEvent_iff f u ω hc]
  constructor
  · intro h
    exact ⟨_, h, boundedClosedExitTime_touch f T ω hc (h.trans_lt hu)⟩
  · rintro ⟨s, hsu, hs⟩
    have hmem : s ∈ ({v | v ≤ T ∧ f v ω ≤ 0} ∪ {T}) :=
      Or.inl ⟨hsu.trans hu.le, hs⟩
    exact (csInf_le ⟨0, fun _ _ => bot_le⟩ hmem).trans hsu

private def huaPickrellShiftedMargin (c : ℂ) (r δ R : ℝ) (a : Time)
    (u : Time) (p : Path (LP (1/2))) : ℝ :=
  huaPickrellContourMargin c r δ R (p (a + u)).1

private theorem continuous_huaPickrellShiftedMargin (c : ℂ) (r δ R : ℝ)
    (a : Time) (p : Path (LP (1/2))) :
    Continuous (fun u => huaPickrellShiftedMargin c r δ R a u p) :=
  (continuous_huaPickrellContourMargin c r δ R).comp
    (continuous_subtype_val.comp (p.continuous.comp (continuous_const.add continuous_id)))

/-- The first closed margin exit after deterministic time `a`, capped at
`a + T`. The sample is an actual continuous path, so the clock needs no
exceptional set or filtration completion to be a stopping time. -/
def huaPickrellContourStop (c : ℂ) (r δ R : ℝ) (a T : Time)
    (p : Path (LP (1/2))) : WithTop Time :=
  (↑(a + boundedClosedExitTime (huaPickrellShiftedMargin c r δ R a) T p) : WithTop Time)

theorem isStoppingTime_huaPickrellContourStop (c : ℂ) (r δ R : ℝ) (a T : Time) :
    IsStoppingTime pathFiltration (huaPickrellContourStop c r δ R a T) := by
  let f := huaPickrellShiftedMargin c r δ R a
  intro t
  by_cases hStart : a ≤ t
  · by_cases hCap : a + T ≤ t
    · have hEq : {p | huaPickrellContourStop c r δ R a T p ≤ (t : WithTop Time)} = univ := by
        ext p
        simp only [mem_ofPred_eq, mem_univ, iff_true, huaPickrellContourStop, WithTop.coe_le_coe]
        exact (add_le_add_right (boundedClosedExitTime_le f T p) a).trans hCap
      rw [hEq]
      exact MeasurableSet.univ
    · have hSub : a + (t - a) = t := by rw [add_comm, tsub_add_cancel_of_le hStart]
      have hu : t - a < T := by
        apply (add_lt_add_iff_left a).mp
        rw [hSub]
        exact lt_of_not_ge hCap
      have hEq : {p | huaPickrellContourStop c r δ R a T p ≤ (t : WithTop Time)} =
          closedPrefixEvent f (t - a) := by
        ext p
        simp only [mem_ofPred_eq, huaPickrellContourStop, WithTop.coe_le_coe]
        conv_lhs => rw [← hSub, add_le_add_iff_left]
        exact boundedClosedExitTime_le_iff_of_lt f hu p
          (continuous_huaPickrellShiftedMargin c r δ R a p)
      rw [hEq]
      simp only [closedPrefixEvent, ofPred_forall, ofPred_exists]
      apply MeasurableSet.iInter
      intro m
      apply MeasurableSet.iUnion
      intro k
      let u := min (TopologicalSpace.denseSeq Time k) (t - a)
      have hle : a + u ≤ t := hSub ▸ add_le_add_right (min_le_right _ _) a
      have hm : Measurable[pathFiltration t] (f u) :=
        (continuous_huaPickrellContourMargin c r δ R).measurable.comp
          (measurable_subtype_coe.comp (pathFiltration_measurable_eval (a + u) t hle))
      exact measurableSet_lt hm measurable_const
  · have hEq : {p | huaPickrellContourStop c r δ R a T p ≤ (t : WithTop Time)} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, huaPickrellContourStop,
        WithTop.coe_le_coe, not_le]
      exact (lt_of_not_ge hStart).trans_le (le_add_of_nonneg_right bot_le)
    rw [hEq]
    exact @MeasurableSet.empty _ (pathFiltration t)

/-- The clock stays between the deterministic start and terminal cap. -/
theorem huaPickrellContourStop_bounds (c : ℂ) (r δ R : ℝ) (a T : Time)
    (p : Path (LP (1/2))) :
    (a : WithTop Time) ≤ huaPickrellContourStop c r δ R a T p ∧
      huaPickrellContourStop c r δ R a T p ≤ ((a + T : Time) : WithTop Time) := by
  simp only [huaPickrellContourStop, WithTop.coe_le_coe]
  exact ⟨le_add_of_nonneg_right bot_le,
    add_le_add_right (boundedClosedExitTime_le _ _ _) _⟩

/-- Strict initial margin makes a positive-duration clock advance past the
start. -/
theorem lt_huaPickrellContourStop_of_pos {c : ℂ} {r δ R : ℝ} {a T : Time}
    (hT : 0 < T) {p : Path (LP (1/2))}
    (hStart : 0 < huaPickrellContourMargin c r δ R (p a).1) :
    (a : WithTop Time) < huaPickrellContourStop c r δ R a T p := by
  let f := huaPickrellShiftedMargin c r δ R a
  have hPos : 0 < boundedClosedExitTime f T p := by
    by_contra! h
    have hZero : boundedClosedExitTime f T p = 0 := le_antisymm h bot_le
    have hLt : boundedClosedExitTime f T p < T := by simpa only [hZero] using hT
    have hTouch := boundedClosedExitTime_touch f T p
      (continuous_huaPickrellShiftedMargin c r δ R a p) hLt
    rw [hZero] at hTouch
    exact hStart.not_ge (by simpa [f, huaPickrellShiftedMargin] using hTouch)
  simp only [huaPickrellContourStop, WithTop.coe_lt_coe]
  exact lt_add_of_pos_right a hPos

/-- Positive floor and all three upper bounds on every spectral point through
the stopping time, including contact. A strictly positive floor makes the
contour zero-free on the entire stopped interval. -/
theorem huaPickrellContourStop_through {c : ℂ} {r δ R : ℝ} {a T : Time}
    {p : Path (LP (1/2))}
    (hStart : 0 ≤ huaPickrellContourMargin c r δ R (p a).1)
    {t : Time} (hat : a ≤ t)
    (ht : (t : WithTop Time) ≤ huaPickrellContourStop c r δ R a T p)
    {z : ℂ} (hz : z ∈ sphere c |r|) :
    δ ≤ ‖(p t).1.1 z‖ ∧
      ‖(p t).1.1 z‖ ≤ R ∧ ‖deriv (p t).1.1 z‖ ≤ R ∧ ‖deriv (deriv (p t).1.1) z‖ ≤ R := by
  let f := huaPickrellShiftedMargin c r δ R a
  have hSub : a + (t - a) = t := by rw [add_comm, tsub_add_cancel_of_le hat]
  have hle : t - a ≤ boundedClosedExitTime f T p := by
    apply (add_le_add_iff_left a).mp
    rw [hSub]
    exact WithTop.coe_le_coe.mp ht
  have hInit : 0 ≤ f 0 p := by simpa [f, huaPickrellShiftedMargin] using hStart
  have hSafe := boundedClosedExitTime_nonneg_through f T p
    (continuous_huaPickrellShiftedMargin c r δ R a p) hInit (t-a) hle
  change 0 ≤ huaPickrellContourMargin c r δ R (p (a + (t - a))).1 at hSafe
  rw [hSub, huaPickrellContourMargin, le_min_iff, sub_nonneg, sub_nonneg] at hSafe
  obtain ⟨h0, h1, h2⟩ := huaPickrellContourCap_bounds (p t).1 hz
  exact ⟨hSafe.1.trans (huaPickrellContourFloor_le (p t).1 hz),
    h0.trans hSafe.2, h1.trans hSafe.2, h2.trans hSafe.2⟩

/-- The positive-margin initial event belongs to the raw past at the
chosen deterministic start. -/
theorem measurableSet_huaPickrellContourStartsSafe (c : ℂ) (r δ R : ℝ) (a : Time) :
    MeasurableSet[pathFiltration a]
      {p : Path (LP (1/2)) | 0 < huaPickrellContourMargin c r δ R (p a).1} :=
  measurableSet_lt measurable_const
    ((continuous_huaPickrellContourMargin c r δ R).measurable.comp
      (measurable_subtype_coe.comp (pathFiltration_measurable_eval a a le_rfl)))

/-- The positive floor from the clock holds at all spectral points and
times of the stopped interval on a single almost-sure event. -/
theorem ae_huaPickrellContourStop_nonzero {μ : Measure (Path (LP (1/2)))}
    {c : ℂ} {r δ R : ℝ} {a T : Time} (hδ : 0 < δ)
    (hStart : ∀ᵐ p ∂μ, 0 ≤ huaPickrellContourMargin c r δ R (p a).1) :
    ∀ᵐ p ∂μ, ∀ t : Time, a ≤ t →
      (t : WithTop Time) ≤ huaPickrellContourStop c r δ R a T p →
      ∀ z ∈ sphere c |r|, (p t).1.1 z ≠ 0 :=
  hStart.mono fun _ hSafe _ hat ht _ hz =>
    norm_pos_iff.mp (hδ.trans_le (huaPickrellContourStop_through hSafe hat ht hz).1)

/-- Strict margin throughout a closed deterministic interval leaves the
clock at the terminal cap. -/
theorem huaPickrellContourStop_eq_cap_of_pos {c : ℂ} {r δ R : ℝ}
    {a T : Time} {p : Path (LP (1/2))}
    (h : ∀ t ∈ Icc a (a + T), 0 < huaPickrellContourMargin c r δ R (p t).1) :
    huaPickrellContourStop c r δ R a T p = ((a + T : Time) : WithTop Time) := by
  let f := huaPickrellShiftedMargin c r δ R a
  have hEmpty : {v | v ≤ T ∧ f v p ≤ 0} = ∅ := by
    ext v
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and_or, not_le]
    exact or_iff_not_imp_left.mpr fun hv => h _ ⟨le_add_of_nonneg_right bot_le,
      add_le_add_right (not_lt.mp hv) a⟩
  simp only [huaPickrellContourStop, boundedClosedExitTime, hEmpty, f, empty_union,
    csInf_singleton]


/-- A fixed contour free of zeros throughout a closed time interval
admits a uniform positive floor and a uniform upper jet bound there.
The corresponding stopped time then reaches the terminal cap. -/
theorem exists_huaPickrellContourStop_eq_cap_of_nonzero {c : ℂ} {r : ℝ}
    {a T : Time} {p : Path (LP (1/2))}
    (h : ∀ t ∈ Icc a (a + T), ∀ z ∈ sphere c |r|, (p t).1.1 z ≠ 0) :
    ∃ δ R : ℝ, 0 < δ ∧
      (∀ t ∈ Icc a (a + T), 0 < huaPickrellContourMargin c r δ R (p t).1) ∧
      huaPickrellContourStop c r δ R a T p = ((a + T : Time) : WithTop Time) := by
  let K := Icc a (a + T)
  have hK : K.Nonempty := ⟨a, le_rfl, le_add_of_nonneg_right bot_le⟩
  have hFloor : Continuous (fun t => huaPickrellContourFloor c r (p t).1) :=
    (continuous_huaPickrellContourFloor c r).comp (continuous_subtype_val.comp p.continuous)
  have hCap : Continuous (fun t => huaPickrellContourCap c r (p t).1) :=
    (continuous_huaPickrellContourCap c r).comp (continuous_subtype_val.comp p.continuous)
  obtain ⟨s, hs, hMin⟩ := isCompact_Icc.exists_isMinOn hK hFloor.continuousOn
  obtain ⟨u, _, hMax⟩ := isCompact_Icc.exists_isMaxOn hK hCap.continuousOn
  have hs' := (huaPickrellContourFloor_pos_iff (p s).1).mpr (h s hs)
  let δ := huaPickrellContourFloor c r (p s).1 / 2
  let R := huaPickrellContourCap c r (p u).1 + 1
  have hMargin : ∀ t ∈ K, 0 < huaPickrellContourMargin c r δ R (p t).1 := by
    intro t ht
    rw [huaPickrellContourMargin, lt_min_iff, sub_pos, sub_pos]
    exact ⟨(half_lt_self hs').trans_le ((isMinOn_iff.mp hMin) t ht),
      ((isMaxOn_iff.mp hMax) t ht).trans_lt (lt_add_one _)⟩
  refine ⟨δ, R, half_pos hs', hMargin, ?_⟩
  exact huaPickrellContourStop_eq_cap_of_pos hMargin

/-- A pathwise zero-free interval is attained by the countable family
with floor `1/(n+1)` and cap `n+1`. -/
theorem exists_huaPickrellContourStop_nat_eq_cap_of_nonzero {c : ℂ} {r : ℝ}
    {a T : Time} {p : Path (LP (1/2))}
    (h : ∀ t ∈ Icc a (a + T), ∀ z ∈ sphere c |r|, (p t).1.1 z ≠ 0) :
    ∃ n : ℕ,
      (∀ t ∈ Icc a (a + T),
        0 < huaPickrellContourMargin c r (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (p t).1) ∧
      huaPickrellContourStop c r (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) a T p =
        ((a + T : Time) : WithTop Time) := by
  obtain ⟨δ, R, hδ, hMargin, _⟩ := exists_huaPickrellContourStop_eq_cap_of_nonzero h
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) R)
  have hn₁ : (1 / δ : ℝ) < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn₂ : R < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hnδ : 1 / ((n : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hn₁.trans (lt_add_one _))
  have hNR : R < (n : ℝ) + 1 := hn₂.trans (lt_add_one _)
  have hSafe : ∀ t ∈ Icc a (a + T),
      0 < huaPickrellContourMargin c r (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (p t).1 := by
    intro t ht
    have ht' := hMargin t ht
    simp only [huaPickrellContourMargin, lt_min_iff, sub_pos] at ht' ⊢
    exact ⟨hnδ.trans ht'.1, ht'.2.trans hNR⟩
  exact ⟨n, hSafe, huaPickrellContourStop_eq_cap_of_pos hSafe⟩

set_option maxHeartbeats 700000 in
/-- Under restriction to the initial good event, the positive floor
holds on one common almost-sure event for the whole stopped interval. -/
theorem ae_huaPickrellContourStop_nonzero_on_startsSafe (μ : Measure (Path (LP (1/2))))
    {c : ℂ} {r δ R : ℝ} {a T : Time} (hδ : 0 < δ) :
    ∀ᵐ p ∂μ.restrict {p | 0 < huaPickrellContourMargin c r δ R (p a).1},
      ∀ t : Time, a ≤ t →
        (t : WithTop Time) ≤ huaPickrellContourStop c r δ R a T p →
        ∀ z ∈ sphere c |r|, (p t).1.1 z ≠ 0 := by
  apply ae_huaPickrellContourStop_nonzero (μ := μ.restrict _) hδ
  have hA : MeasurableSet {p : Path (LP (1/2)) |
      0 < huaPickrellContourMargin c r δ R (p a).1} :=
    pathFiltration.le a _ (measurableSet_huaPickrellContourStartsSafe c r δ R a)
  filter_upwards [ae_restrict_mem (μ := μ) hA] with p hp
  exact (show 0 < huaPickrellContourMargin c r δ R (p a).1 from hp).le

end GLNSpde
