module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped

/-! Pathwise stability of a compact survival decision under uniform convergence. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Strict survival at an observation before the cap is exactly membership
in the open state interval throughout the closed observation prefix. -/
theorem scalarInteriorExit_survives_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ)
    {T t : ℝ≥0} (ht : t < T) (ω : Ω) (hX : Continuous (fun s => X s ω)) :
    t < scalarInteriorExit X l u T ω ↔ ∀ s ≤ t, X s ω ∈ Ioo l u := by
  constructor
  · intro hs s hst
    have hpos := boundedClosedExitTime_before (scalarInteriorSensor X l u) T ω
      s (hst.trans_lt hs)
    exact ⟨sub_pos.mp (lt_min_iff.mp hpos).1, sub_pos.mp (lt_min_iff.mp hpos).2⟩
  · intro h
    by_contra! hle
    have hclosed := boundedClosedExitTime_touch (scalarInteriorSensor X l u) T ω
      (scalarInteriorSensor_continuous X l u ω hX) (hle.trans_lt ht)
    have hp := h _ hle
    exact not_le_of_gt (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2)) hclosed

/-- Before the cap, a path started in the open interval first exits by
touching an endpoint. -/
theorem scalarInteriorExit_terminal_eq_endpoint {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (T : ℝ≥0) (ω : Ω) (hX : Continuous (fun s => X s ω))
    (hl : l < X 0 ω) (hu : X 0 ω < u)
    (hτ : scalarInteriorExit X l u T ω < T) :
    X (scalarInteriorExit X l u T ω) ω = l ∨ X (scalarInteriorExit X l u T ω) ω = u := by
  have hb := scalarInteriorExit_bounds X l u T ω hX (zero_le.trans_lt hτ) hl hu le_rfl
  have ht := boundedClosedExitTime_touch (scalarInteriorSensor X l u) T ω
    (scalarInteriorSensor_continuous X l u ω hX) hτ
  change min (X (scalarInteriorExit X l u T ω) ω - l)
    (u - X (scalarInteriorExit X l u T ω) ω) ≤ 0 at ht
  rcases min_le_iff.mp ht with h | h
  · exact Or.inl (le_antisymm (sub_nonpos.mp h) hb.1)
  · exact Or.inr (le_antisymm hb.2 (sub_nonpos.mp h))

/-- In strictly nested intervals, an exit prefix from the smaller interval
lies strictly before the enlarged exit whenever the smaller cap does. -/
theorem scalarInteriorExit_lt_enlarged {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {l l' u u' : ℝ} (hl' : l' < l) (hu' : u < u')
    {T T' : ℝ≥0} (hT : 0 < T) (hTT' : T < T') (ω : Ω)
    (hX : Continuous (fun s => X s ω)) (hl : l < X 0 ω) (hu : X 0 ω < u) :
    scalarInteriorExit X l u T ω < scalarInteriorExit X l' u' T' ω := by
  have ht : scalarInteriorExit X l u T ω < T' :=
    (boundedClosedExitTime_le _ _ _).trans_lt hTT'
  apply (scalarInteriorExit_survives_iff X l' u' ht ω hX).2
  intro s hs
  obtain ⟨hsl, hsu⟩ := scalarInteriorExit_bounds X l u T ω hX hT hl hu hs
  exact ⟨hl'.trans_le hsl, hsu.trans_lt hu'⟩

/-- A uniformly close path has the same finite-horizon survival decision
when the limiting path stays in the open interval or reaches the strict
exterior. An exact boundary touch with no excursion is excluded. -/
theorem scalarInteriorExit_survival_stable {Ω : Type*} {ι : Type*}
    (Y : ι → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) (l u : ℝ)
    {T t : ℝ≥0} (ht : t < T) (ω : Ω) {F : Filter ι}
    (hX : Continuous (fun s => X s ω)) (hY : ∀ n, Continuous (fun s => Y n s ω))
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in F, ∀ s ≤ t, dist (Y n s ω) (X s ω) < ε)
    (hrobust : t < scalarInteriorExit X l u T ω ∨
      ∃ s ≤ t, X s ω < l ∨ u < X s ω) :
    ∀ᶠ n in F, t < scalarInteriorExit (Y n) l u T ω ↔ t < scalarInteriorExit X l u T ω := by
  rcases hrobust with halive | ⟨s, hst, hleft | hright⟩
  · have hpos := (scalarInteriorExit_survives_iff X l u ht ω hX).1 halive
    obtain ⟨s, hst, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ (scalarInteriorSensor_continuous X l u ω hX).continuousOn
    let ε := scalarInteriorSensor X l u s ω
    have hε : 0 < ε := lt_min (sub_pos.mpr (hpos s hst.2).1) (sub_pos.mpr (hpos s hst.2).2)
    filter_upwards [hclose ε hε] with n hn
    refine iff_of_true ((scalarInteriorExit_survives_iff (Y n) l u ht ω (hY n)).2 ?_) halive
    intro r hrt
    have hm := hmin (show r ∈ Icc 0 t from ⟨zero_le, hrt⟩)
    change ε ≤ min (X r ω - l) (u - X r ω) at hm
    have hd := hn r hrt
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith only [hd.1, (le_min_iff.mp hm).1],
      by linarith only [hd.2, (le_min_iff.mp hm).2]⟩
  · filter_upwards [hclose (l - X s ω) (sub_pos.mpr hleft)] with n hn
    have hd := hn s hst
    rw [Real.dist_eq, abs_lt] at hd
    have hy : Y n s ω < l := by linarith only [hd.2]
    exact iff_of_false
      (fun he => hy.not_ge ((scalarInteriorExit_survives_iff (Y n) l u ht ω (hY n)).1 he s hst).1.le)
      (fun he => hleft.not_ge ((scalarInteriorExit_survives_iff X l u ht ω hX).1 he s hst).1.le)
  · filter_upwards [hclose (X s ω - u) (sub_pos.mpr hright)] with n hn
    have hd := hn s hst
    rw [Real.dist_eq, abs_lt] at hd
    have hy : u < Y n s ω := by linarith only [hd.1]
    exact iff_of_false
      (fun he => hy.not_ge ((scalarInteriorExit_survives_iff (Y n) l u ht ω (hY n)).1 he s hst).2.le)
      (fun he => hright.not_ge ((scalarInteriorExit_survives_iff X l u ht ω hX).1 he s hst).2.le)

end InterlacingDiffusions.Stochastic
