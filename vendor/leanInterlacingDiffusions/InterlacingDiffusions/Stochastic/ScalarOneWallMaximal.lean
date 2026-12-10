module

public import InterlacingDiffusions.Stochastic.ScalarOneWallLifetime
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallOccupation

/-! Maximality of the actual one-sided reflecting lifetime and zero physical
wall sojourn on the surviving path. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.ScalarOneWallExhaustion

/-- The artificial boundaries eventually leave every compact subset of the
half-closed reflecting state interval. -/
theorem eventually_cutoff_avoids_compact
    {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (E : ScalarOneWallExhaustion I isLower wall)
    {K : Set ℝ} (hK : IsCompact K) (hKS : K ⊆ insert wall I) :
    ∀ᶠ n in atTop, E.cutoff n ∉ K := by
  by_cases hne : K.Nonempty
  · cases isLower
    · let v := sInf K
      have hv : v ∈ K := hK.sInf_mem hne
      rcases hKS hv with hEq | hI
      · have hvw : v = wall := hEq
        exact Eventually.of_forall fun n hn =>
          (not_le_of_gt (E.wall_gap n))
            (hvw.symm.le.trans (csInf_le hK.bddBelow hn))
      · obtain ⟨N, hN⟩ := E.covers v hI
        filter_upwards [eventually_ge_atTop N] with n hn hIn
        have hlt : E.cutoff n < v := (E.ordered N n hn).trans_lt hN
        exact (not_le_of_gt hlt) (csInf_le hK.bddBelow hIn)
    · let v := sSup K
      have hv : v ∈ K := hK.sSup_mem hne
      rcases hKS hv with hEq | hI
      · have hvw : v = wall := hEq
        exact Eventually.of_forall fun n hn =>
          (not_le_of_gt (E.wall_gap n))
            ((le_csSup hK.bddAbove hn).trans hvw.le)
      · obtain ⟨N, hN⟩ := E.covers v hI
        filter_upwards [eventually_ge_atTop N] with n hn hIn
        have hlt : v < E.cutoff n := hN.trans_le (E.ordered N n hn)
        exact (not_le_of_gt hlt) (le_csSup hK.bddAbove hIn)
  · exact Eventually.of_forall fun n hn => hne ⟨E.cutoff n, hn⟩

end InterlacingDiffusions.ScalarOneWallExhaustion

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {ξ : Ω → ℝ}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind σ b E ξ)

/-- A compact clock strictly before its time cap is an actual spatial hit
at the artificial boundary of the glued path. -/
theorem spatial_exit_of_lt_horizon : ∀ᵐ ω ∂P, ∀ n,
    F.clock n ω < scalarInteriorHorizon n → F.path (F.clock n ω) ω = E.cutoff n := by
  filter_upwards [F.path_push_prefix, F.path_mem_prefix] with ω hPath hMem n hlt
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (F.compact n).path ω t
  let q := halfLineSensor (!isLower) (E.cutoff n) X
  have hclock : F.clock n = boundedClosedExitTime q (scalarInteriorHorizon n) :=
    scalarOneWallClock_eq_closedExit E n X
  have hTouch : q (F.clock n ω) ω ≤ 0 := by
    rw [hclock] at hlt ⊢
    exact boundedClosedExitTime_touch q _ ω
      (halfLineSensor_continuous _ _ X ω ((F.compact n).path ω).continuous) hlt
  have hEq : F.path (F.clock n ω) ω = X (F.clock n ω) ω := (hPath n _ le_rfl).1
  have hXMem : X (F.clock n ω) ω ∈ Icc (E.lower n) (E.upper n) := by
    rw [← hEq]
    exact hMem n _ le_rfl
  rw [hEq]
  cases isLower
  · change X (F.clock n ω) ω - E.cutoff n ≤ 0 at hTouch
    exact le_antisymm (sub_nonpos.mp hTouch) hXMem.1
  · change E.cutoff n - X (F.clock n ω) ω ≤ 0 at hTouch
    exact le_antisymm hXMem.2 (sub_nonpos.mp hTouch)

/-- Every compact clock is strictly before the lifetime. A later larger
chart leaves a strict spatial margin, and its time horizon is also larger. -/
theorem clock_strict_lt_lifetime : ∀ᵐ ω ∂P, ∀ n,
    (F.clock n ω : WithTop ℝ≥0) < F.lifetime ω := by
  filter_upwards [F.consistency_event, F.spatial_exit_of_lt_horizon, F.path_mem_prefix]
    with ω hCon hHit hMem n
  obtain ⟨m, hnm, hcut⟩ := E.exists_strictly_larger_chart n
  have hle := (hCon n m hnm.le).1
  have hcap : scalarInteriorHorizon n < scalarInteriorHorizon m := by
    change (n : ℝ≥0) + 1 < (m : ℝ≥0) + 1
    gcongr
  have hlt : F.clock n ω < F.clock m ω := by
    by_contra! hrev
    have he := le_antisymm hle hrev
    have hM := hHit m (he ▸ (F.clock_le_horizon n ω).trans_lt hcap)
    have hSmall := hMem n (F.clock n ω) le_rfl
    rw [he, hM] at hSmall
    cases isLower
    · exact (not_le_of_gt hcut) hSmall.1
    · exact (not_le_of_gt hcut) hSmall.2
  exact (WithTop.coe_lt_coe.mpr hlt).trans_le
    (le_iSup (fun n => (F.clock n ω : WithTop ℝ≥0)) m)

/-- At finite lifetime the actual artificial hits approach it from below
and eventually avoid any compact subset of the half-closed state space. -/
theorem finite_lifetime_compact_escape : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω = (L : WithTop ℝ≥0) → ∀ K : Set ℝ, IsCompact K → K ⊆ insert wall I →
      ∀ᶠ n in atTop, F.clock n ω < L ∧
        F.path (F.clock n ω) ω = E.cutoff n ∧ F.path (F.clock n ω) ω ∉ K := by
  filter_upwards [F.spatial_exit_of_lt_horizon, F.clock_strict_lt_lifetime] with ω hHit hLt L hL K hK hKS
  obtain ⟨N, hN⟩ := scalarInteriorHorizon_covers L
  filter_upwards [E.eventually_cutoff_avoids_compact hK hKS, eventually_ge_atTop N]
    with n hK nN
  have hlt : F.clock n ω < L :=
    WithTop.coe_lt_coe.mp (hL ▸ hLt n)
  have he := hHit n ((hlt.trans hN).trans_le (scalarInteriorHorizon_monotone nN))
  exact ⟨hlt, he, he ▸ hK⟩

/-- The actual increasing clocks tend to a finite lifetime from below. -/
theorem clock_tendsto_finite_lifetime : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω = (L : WithTop ℝ≥0) →
      Tendsto (fun n => F.clock n ω) atTop (𝓝[<] L) := by
  filter_upwards [F.consistency_event, F.clock_strict_lt_lifetime] with ω hc hlt L hL
  have hmono : Monotone (fun n => F.clock n ω) := fun n m hnm => (hc n m hnm).1
  have hFin (n) : F.clock n ω < L := WithTop.coe_lt_coe.mp (hL ▸ hlt n)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall hFin⟩
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp
      (by rw [hL]; exact WithTop.coe_lt_coe.mpr ht)
    exact eventually_atTop.mpr ⟨n, fun m hnm => hn.trans_le (hmono hnm)⟩
  · intro t ht
    exact Eventually.of_forall fun n => (hFin n).trans ht

/-- A finite lifetime cannot occur while the surviving path stays in a
compact subset of the original half-closed state space near that time. -/
theorem finite_lifetime_not_eventually_in_compact : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω = (L : WithTop ℝ≥0) → ∀ K : Set ℝ, IsCompact K → K ⊆ insert wall I →
      ¬ (∀ᶠ t in 𝓝[<] L, F.path t ω ∈ K) := by
  filter_upwards [F.finite_lifetime_compact_escape, F.clock_tendsto_finite_lifetime]
    with ω hEscape hClock L hL K hK hKS hNear
  have hIn := (hClock L hL).eventually hNear
  have hOut := (hEscape L hL K hK hKS).mono fun _ h => h.2.2
  obtain ⟨n, hn, hn'⟩ := (hIn.and hOut).exists
  exact hn' hn

/-- Zero Lebesgue occupation of the physical wall on the whole surviving
path, obtained from the checked original-coefficient compact occupations. -/
theorem wall_occupation_zero_before_lifetime
    {a : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (F' : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      (r.toNNReal : WithTop ℝ≥0) < F'.lifetime ω → F'.path r.toNNReal ω ≠ wall := by
  have hOcc (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (F'.clock n ω : ℝ)),
      (F'.compact n).path ω r.toNNReal ≠ wall := by
    have hD : ScalarRegularEndpointLimits a b I (if isLower then E.lower n else E.upper n) := by
      simpa only [E.physical_wall] using D
    have hDom : Icc (E.lower n) (E.upper n) \ {if isLower then E.lower n else E.upper n} ⊆ I := by
      simpa only [E.physical_wall] using E.chart_subset n
    simpa only [E.physical_wall, clock, scalarOneWallClock] using
      (F'.compact n).wall_occupation_zero_of_bcPlus R hD hDom (E.lower_lt_upper n).le
        (F'.initial_mem n) (scalarInteriorHorizon n)
  filter_upwards [F'.path_push_prefix, ae_all_iff.mpr hOcc] with ω hPath hOccω
  have hAll : ∀ᵐ r ∂(volume : Measure ℝ), ∀ n,
      r ∈ Ioc (0 : ℝ) (F'.clock n ω : ℝ) → (F'.compact n).path ω r.toNNReal ≠ wall :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Ioc).mp (hOccω n)
  filter_upwards [ae_restrict_of_ae hAll, ae_restrict_mem measurableSet_Ioi] with r hAt hr hLive
  obtain ⟨n, hn⟩ := (F'.clock_lt_lifetime_coverage ω r.toNNReal).mp hLive
  have hrn : r ≤ (F'.clock n ω : ℝ) := Real.toNNReal_le_iff_le_coe.mp hn.le
  rw [(hPath n _ hn.le).1]
  exact hAt n ⟨hr, hrn⟩

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily

namespace InterlacingDiffusions.Stochastic

/-- Any deterministic start in the original half-closed interval, including
the reflecting wall, has a genuine one-sided reflected lifetime solution
on the supplied Brownian basis. -/
theorem exists_scalarOneWallLifetime_of_bcPlus
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) {wall : ℝ} (D : ScalarRegularEndpointLimits a b I wall)
    (hWall : wall ∈ closure I)
    (hSide : ∀ y ∈ I, if isLower then wall < y else y < wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    {x : ℝ} (hx : x ∈ insert wall I) :
    ∃ E : ScalarOneWallExhaustion I isLower wall,
      Nonempty (ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E
        (fun _ => x)) := by
  obtain ⟨E, hE⟩ := ScalarOneWallExhaustion.exists_for_initial R.isOpen R.ordConnected hWall hSide hx
  exact ⟨E, exists_scalarOneWallFamily_of_bcPlus hB ℱ hBa hind hnull R D E L hb hρ hnoise
    (fun _ => x) stronglyMeasurable_const (fun n _ => (hE n).1) (fun n _ => (hE n).2)⟩

end InterlacingDiffusions.Stochastic
