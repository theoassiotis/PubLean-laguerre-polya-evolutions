import GLNSpde.Finite.StrictGLBarrierMaximalStopped

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace GLNSpde
open Draft LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
variable {n : ℕ}

private theorem compact_through_sensor_exit (m : ℕ) (g : (Fin n → ℝ) → ℝ)
    (r : ℝ) (T : Time) (p : Path (WPlus n))
    (h0 : (p 0).val ∈ ISDE.Finite.strictInterior n m) :
    let q := fun t (p : Path (WPlus n)) =>
      min (r - g (p t).val) (ISDE.Finite.strictInteriorSensor n m (p t).val)
    ∀ t ≤ boundedClosedExitTime q T p, (p t).val ∈ ISDE.Finite.strictCompact n m := by
  dsimp only
  let q := fun t (p : Path (WPlus n)) =>
    min (r - g (p t).val) (ISDE.Finite.strictInteriorSensor n m (p t).val)
  let τ := boundedClosedExitTime q T p
  have hBefore (t : Time) (ht : t < τ) : (p t).val ∈ ISDE.Finite.strictCompact n m :=
    ISDE.Finite.strictInterior_subset n m ((ISDE.Finite.strictInteriorSensor_pos_iff n m _).mp
      ((lt_min_iff.mp (boundedClosedExitTime_before q T p t ht)).2))
  have hEnd : (p τ).val ∈ ISDE.Finite.strictCompact n m := by
    rcases eq_zero_or_pos τ with hτ | hτ
    · rw [hτ]
      exact ISDE.Finite.strictInterior_subset n m h0
    · have hS : closure (Iio τ) ⊆ (fun t => (p t).val) ⁻¹' ISDE.Finite.strictCompact n m :=
        closure_minimal hBefore ((ISDE.Finite.isCompact_strictCompact n m).isClosed.preimage
          (continuous_subtype_val.comp p.continuous))
      apply hS
      rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0,hτ⟩)]
      exact mem_Iic.mpr le_rfl
  intro t ht
  exact (lt_or_eq_of_le ht).elim (hBefore t) (fun he => he ▸ hEnd)

/-- The finite strict-path maximal estimate for the exact GL generator.
The strict support premise is supplied by the canonical closed law adapter. -/
theorem strictGL_barrier_maximal_of_strict_support (θ : ℝ) (x : StrictWPlus n)
    (hStrict : ∀ᵐ p ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))),
      ∀ t, (p t).val ∈ ISDE.Finite.strictPositiveFiniteChamber n)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, ContDiffAt ℝ ∞ F z)
    (hF0 : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, 0 ≤ F z)
    (hL : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, glFormalGenerator θ F z ≤ 0)
    (T : Time) {r : ℝ} (hr : 0 < r) :
    r * (closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))).real
      {p | ∃ t ≤ T, r ≤ F (p t).val} ≤ F x.val.val := by
  let P := (closedGLFiniteLaw θ x.val : Measure (Path (WPlus n)))
  let A : Set (Path (WPlus n)) := {p | ∃ t ≤ T, r ≤ F (p t).val}
  by_cases hRx : r ≤ F x.val.val
  · exact (mul_le_mul_of_nonneg_left (show P.real A ≤ 1 from by
      simpa using measureReal_mono (μ := P) (subset_univ A)) hr.le).trans (by simpa using hRx)
  have hx : x.val.val ∈ ISDE.Finite.strictPositiveFiniteChamber n := x.property
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (ISDE.Finite.eventually_subset_strictInterior isCompact_singleton (singleton_subset_iff.mpr hx))
  let E (j : ℕ) : Set (Path (WPlus n)) :=
    {p | (∀ t ≤ T, (p t).val ∈ ISDE.Finite.strictCompact n (j+n₀)) ∧ p ∈ A}
  have hE (j : ℕ) : r * P.real (E j) ≤ F x.val.val := by
    let m := j+n₀
    have hxm : x.val.val ∈ ISDE.Finite.strictInterior n (m+1) :=
      hn₀ (m+1) (by dsimp [m]; omega) (mem_singleton _)
    obtain ⟨g,hg,hgK,hgS,hgNear⟩ := exists_strictGL_symmetricInsertion
      (ISDE.Finite.isCompact_strictCompact n (m+1))
      (ISDE.Finite.strictCompact_subset n (m+1)) F hF
    let q := fun t (p : Path (WPlus n)) =>
      min (r - g (p t).val) (ISDE.Finite.strictInteriorSensor n (m+1) (p t).val)
    let τ := boundedClosedExitTime q T
    have hqa : StronglyAdapted pathFiltration q := fun t =>
      ((continuous_const.sub (hg.continuous.comp continuous_subtype_val)).min
        ((ISDE.Finite.continuous_strictInteriorSensor n (m+1)).comp continuous_subtype_val)).comp_stronglyMeasurable
          ((pathFiltration_measurable_eval t t le_rfl).stronglyMeasurable)
    have hqc (p : Path (WPlus n)) : Continuous (fun t => q t p) :=
      (continuous_const.sub (hg.continuous.comp (continuous_subtype_val.comp p.continuous))).min
        ((ISDE.Finite.continuous_strictInteriorSensor n (m+1)).comp (continuous_subtype_val.comp p.continuous))
    have hStay : ∀ᵐ p ∂P, ∀ t ≤ τ p, (p t).val ∈ ISDE.Finite.strictCompact n (m+1) := by
      filter_upwards [closedGLFiniteLaw_start θ x.val] with p hp
      apply compact_through_sensor_exit (m+1) g r T p
      rwa [hp]
    obtain ⟨hYi,hYn,hMean⟩ := strictGL_stopped_barrier_expectation θ x F hF hF0 hL q hqa
      (ae_of_all _ hqc) T (ISDE.Finite.isCompact_strictCompact n (m+1))
      (ISDE.Finite.strictCompact_subset n (m+1)) hStay
    let Y (p : Path (WPlus n)) := F (p (τ p)).val
    have hSub : E j ⊆ {p | r ≤ Y p} := by
      intro p hp
      obtain ⟨hPrefix,s,hs,hh⟩ := hp
      have hsK := ISDE.Finite.strictCompact_mono n (Nat.le_succ m) (hPrefix s hs)
      have hgs : g (p s).val = F (p s).val := (hgNear _ hsK).eq_of_nhds
      have hsQ : q s p ≤ 0 := (min_le_left _ _).trans (by rw [hgs]; exact sub_nonpos.mpr hh)
      have hτs : τ p ≤ s := csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hs,hsQ⟩)
      have hQ : q (τ p) p ≤ 0 := boundedClosedExitTime_contact_of_closedPrefixEvent q T p (hqc p)
        ((closedPrefixEvent_iff q T p (hqc p)).mpr ⟨s,hs,hsQ⟩)
      have hτK := hPrefix (τ p) (hτs.trans hs)
      have hSense : 0 < ISDE.Finite.strictInteriorSensor n (m+1) (p (τ p)).val :=
        (ISDE.Finite.strictInteriorSensor_pos_iff n (m+1) _).mpr
          (ISDE.Finite.strictCompact_subset_strictInterior_of_lt n (Nat.lt_succ_self m) hτK)
      have hgτ := (hgNear _ (ISDE.Finite.strictCompact_mono n (Nat.le_succ m) hτK)).eq_of_nhds
      have hle := (min_le_iff.mp hQ).resolve_right (not_le_of_gt hSense)
      change r ≤ F (p (τ p)).val
      rwa [hgτ,sub_nonpos] at hle
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub) hr.le).trans
      ((mul_meas_ge_le_integral_of_nonneg hYn hYi r).trans hMean)
  have hMono : Monotone E := by
    intro i j hij p hp
    exact ⟨fun t ht => ISDE.Finite.strictCompact_mono n (Nat.add_le_add_right hij n₀) (hp.1 t ht),hp.2⟩
  have hUnion : (⋃ j, E j) =ᵐ[P] A := by
    filter_upwards [hStrict] with p hp
    apply propext
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact hj.2
    · intro h
      let z : Time → (Fin n → ℝ) := fun t => (p t).val
      have hzc : Continuous z := continuous_subtype_val.comp p.continuous
      have hK : IsCompact (z '' Icc (0:Time) T) := isCompact_Icc.image hzc
      have hKU : z '' Icc (0:Time) T ⊆ ISDE.Finite.strictPositiveFiniteChamber n := by
        rintro _ ⟨t,ht,rfl⟩
        exact hp t
      obtain ⟨j,hj⟩ := eventually_atTop.mp (ISDE.Finite.eventually_subset_strictInterior hK hKU)
      apply mem_iUnion.mpr
      refine ⟨j,fun t ht => ISDE.Finite.strictInterior_subset n (j+n₀) ?_,h⟩
      exact hj (j+n₀) (Nat.le_add_right _ _) ⟨t,⟨bot_le,ht⟩,rfl⟩
  have hlim : Tendsto (fun j => P.real (E j)) atTop (𝓝 (P.real A)) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hMono
    have hreal := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ j, E j))).comp h
    rwa [measure_congr hUnion] at hreal
  exact le_of_tendsto (tendsto_const_nhds.mul hlim) (Eventually.of_forall hE)

end GLNSpde
