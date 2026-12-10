module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorRawFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorBrownianOscillation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestart
public import InterlacingDiffusions.Stochastic.ScalarInteriorAtomlessness

/-! A genuine compact boundary exit of the exact-(R) scalar family is
followed immediately by a strict excursion to the exterior. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {A C l u : ℝ} {I : Set ℝ}

private theorem scalarInteriorExit_eq_zero_of_initial_not_mem (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) {T : ℝ≥0} (hT : 0 < T) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) (h0 : X 0 ω ∉ Ioo l u) :
    scalarInteriorExit X l u T ω = 0 := by
  have hnp : ¬ 0 < scalarInteriorExit X l u T ω := fun h =>
    h0 ((scalarInteriorExit_survives_iff X l u hT ω hX).1 h 0 le_rfl)
  exact le_antisymm (le_of_not_gt hnp) zero_le

private theorem scalarInteriorExit_bounds_closedStart (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) {T : ℝ≥0} (hT : 0 < T) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) (h0 : X 0 ω ∈ Icc l u)
    {s : ℝ≥0} (hs : s ≤ scalarInteriorExit X l u T ω) : X s ω ∈ Icc l u := by
  by_cases hx : X 0 ω ∈ Ioo l u
  · exact scalarInteriorExit_bounds X l u T ω hX hT hx.1 hx.2 hs
  · rw [scalarInteriorExit_eq_zero_of_initial_not_mem X l u hT ω hX hx] at hs
    simpa only [le_antisymm hs zero_le] using h0

private theorem scalarInteriorExit_terminal_closedStart (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) {T : ℝ≥0} (hT : 0 < T) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) (h0 : X 0 ω ∈ Icc l u)
    (hτ : scalarInteriorExit X l u T ω < T) :
    X (scalarInteriorExit X l u T ω) ω = l ∨
      X (scalarInteriorExit X l u T ω) ω = u := by
  by_cases hx : X 0 ω ∈ Ioo l u
  · exact scalarInteriorExit_terminal_eq_endpoint X l u T ω hX hx.1 hx.2 hτ
  · rw [scalarInteriorExit_eq_zero_of_initial_not_mem X l u hT ω hX hx]
    by_contra! h
    exact hx ⟨lt_of_le_of_ne h0.1 (Ne.symm h.1), lt_of_le_of_ne h0.2 h.2⟩

/-- At a true exit of a compact subinterval, the actual source path crosses
strictly outside immediately. At either endpoint this also applies from
time zero. A larger compact prefix supplies the necessary Itô identity. -/
theorem FixedAnchorRawScalarFamily.ae_strict_crossing
    (F : FixedAnchorRawScalarFamily P B hB ℱ hBa hind a b A C)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc A C ⊆ I)
    (hAl : A < l) (huC : u < C) (x : Ioo A C) (hx : x.val ∈ Icc l u)
    (T : ℝ≥0) (hT : 0 < T) :
    let τ := scalarInteriorExit (F.path x) l u T
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0, τ ω < T → τ ω < v →
      ∃ s, τ ω < s ∧ s < v ∧ (F.path x s ω < l ∨ u < F.path x s ω) := by
  let X := F.path x
  let τ := scalarInteriorExit X l u T
  let l' := (A+l)/2
  let u' := (u+C)/2
  have hA' : A < l' := by dsimp [l']; linarith only [hAl]
  have hl' : l' < l := by dsimp [l']; linarith only [hAl]
  have hu' : u < u' := by dsimp [u']; linarith only [huC]
  have hC' : u' < C := by dsimp [u']; linarith only [huC]
  have hlx := hl'.trans_le hx.1
  have hxu := hx.2.trans_lt hu'
  have hseg : Icc l' u' ⊆ I := (Icc_subset_Icc hA'.le hC'.le).trans hI
  have hxI := hseg ⟨hlx.le, hxu.le⟩
  let U := T + 1
  have hTU : T < U := lt_add_of_pos_right _ (by norm_num)
  have hU : 0 < U := hT.trans hTU
  obtain ⟨S, hPath, N, hN⟩ := F.stopped x l' u' hA' hlx hxu hC' U hU
  obtain ⟨g, _, hg, D, hrep⟩ := S.exists_lamperti_increment_test N hN hU hlx hxu R hseg x.val hxI
  let ρ := scalarInteriorExit X l' u' U
  change S.path = X at hPath
  rw [hPath] at hrep
  have hMono : StrictMonoOn (scalarLampertiPrimitive a x.val) I :=
    strictMonoOn_of_deriv_pos R.ordConnected.convex
      (R.lampertiPrimitive_contDiffOn hxI).continuousOn fun y hy => by
      have hyI := interior_subset hy
      rw [(R.hasDerivAt_lampertiPrimitive hxI hyI).deriv]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive y hyI)))
  have hgMono : StrictMonoOn g (Icc l' u') := fun y hy z hz hyz => by
    rw [hg y hy, hg z hz]
    exact hMono (hseg hy) (hseg hz) hyz
  have hstop := scalarInteriorExit_isStoppingTime ℱ X l u T (F.adapted x) (F.continuous_path x)
  have hBrown := brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hstop
  have hOsc := brownian_origin_oscillates_against_drift hBrown (D : ℝ)
  filter_upwards [hrep, hOsc] with ω hrep hOsc v hτT hτv
  have hX0 : X 0 ω ∈ Icc l u := by
    change F.path x 0 ω ∈ Icc l u
    rw [F.initial]
    exact hx
  have hτU : τ ω < U := hτT.trans hTU
  have hτρ : τ ω < ρ ω := by
    apply (scalarInteriorExit_survives_iff X l' u' hτU ω (F.continuous_path x ω)).2
    intro s hs
    obtain ⟨hsl, hsu⟩ := scalarInteriorExit_bounds_closedStart X l u hT ω
      (F.continuous_path x ω) hX0 hs
    exact ⟨hl'.trans_le hsl, hsu.trans_lt hu'⟩
  have hIn {s : ℝ≥0} (hs : s ≤ ρ ω) : X s ω ∈ Icc l' u' := by
    change s ≤ scalarInteriorExit X l' u' U ω at hs
    rw [← hPath] at hs ⊢
    exact S.prefix_bounds hU hlx hxu ω hs
  let ε := min (v - τ ω) (ρ ω - τ ω)
  have hε : 0 < ε := lt_min (tsub_pos_of_lt hτv) (tsub_pos_of_lt hτρ)
  obtain ⟨hplus,hminus⟩ := hOsc ε hε
  have htime {r : ℝ≥0} (hr : 0 < r) (hrε : r < ε) :
      τ ω < τ ω + r ∧ τ ω+r < v ∧ τ ω+r < ρ ω := by
    have hv : r < v - τ ω := hrε.trans_le (min_le_left _ _)
    have hρ : r < ρ ω - τ ω := hrε.trans_le (min_le_right _ _)
    have h1 : τ ω + r < v := by
      have he : τ ω + (v - τ ω) = v := add_tsub_cancel_of_le hτv.le
      rw [← he]
      exact add_lt_add_right hv _
    have h2 : τ ω + r < ρ ω := by
      have he : τ ω + (ρ ω - τ ω) = ρ ω := add_tsub_cancel_of_le hτρ.le
      rw [← he]
      exact add_lt_add_right hρ _
    exact ⟨lt_add_of_pos_right _ hr, h1, h2⟩
  have hinc (r : ℝ≥0) (hs : τ ω ≤ τ ω + r) (hρ : τ ω+r < ρ ω) :
      |g (X (τ ω+r) ω) - g (X (τ ω) ω) -
        (B (τ ω+r) ω - B (τ ω) ω)| ≤ (D : ℝ) * (r : ℝ) := by
    have hh := hrep (τ ω) (τ ω+r) hs hρ.le
    simpa only [NNReal.coe_add, add_sub_cancel_left] using hh
  rcases scalarInteriorExit_terminal_closedStart X l u hT ω (F.continuous_path x ω) hX0 hτT
    with hleft | hright
  · obtain ⟨r, hr, hrε, hneg⟩ := hminus
    have ⟨hs, hv, hρ⟩ := htime hr hrε
    have hb := (abs_le.mp (hinc r hs.le hρ)).2
    change B (τ ω+r) ω - B (τ ω) ω < -((D : ℝ) * (r : ℝ)) at hneg
    have hglt : g (X (τ ω+r) ω) < g (X (τ ω) ω) := by linarith only [hb, hneg]
    have hlt := (hgMono.lt_iff_lt (hIn hρ.le) (hIn hτρ.le)).1 hglt
    exact ⟨τ ω+r, hs, hv, Or.inl (hleft ▸ hlt)⟩
  · obtain ⟨r, hr, hrε, hpos⟩ := hplus
    have ⟨hs, hv, hρ⟩ := htime hr hrε
    have hb := (abs_le.mp (hinc r hs.le hρ)).1
    change (D : ℝ) * (r : ℝ) < B (τ ω+r) ω - B (τ ω) ω at hpos
    have hglt : g (X (τ ω) ω) < g (X (τ ω+r) ω) := by linarith only [hb, hpos]
    have hlt := (hgMono.lt_iff_lt (hIn hτρ.le) (hIn hρ.le)).1 hglt
    exact ⟨τ ω+r, hs, hv, Or.inr (hright ▸ hlt)⟩

/-- Before the artificial cap, a prescribed positive time is almost surely
distinct from the actual exit time. At a tie the sample is still alive in a
larger compact prefix, where the checked atomlessness applies. -/
theorem FixedAnchorRawScalarFamily.ae_exit_ne_observation
    (F : FixedAnchorRawScalarFamily P B hB ℱ hBa hind a b A C)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc A C ⊆ I)
    (hAl : A < l) (huC : u < C) (x : Ioo A C) (hx : x.val ∈ Icc l u)
    {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) :
    ∀ᵐ ω ∂P, scalarInteriorExit (F.path x) l u T ω ≠ t := by
  let X := F.path x
  let τ := scalarInteriorExit X l u T
  let l' := (A+l)/2
  let u' := (u+C)/2
  have hA' : A < l' := by dsimp [l']; linarith only [hAl]
  have hl' : l' < l := by dsimp [l']; linarith only [hAl]
  have hu' : u < u' := by dsimp [u']; linarith only [huC]
  have hC' : u' < C := by dsimp [u']; linarith only [huC]
  have hlx := hl'.trans_le hx.1
  have hxu := hx.2.trans_lt hu'
  have hT : 0 < T := ht.trans htT
  have hseg : Icc l' u' ⊆ I := (Icc_subset_Icc hA'.le hC'.le).trans hI
  obtain ⟨S, hPath, N, hN⟩ := F.stopped x l' u' hA' hlx hxu hC' T hT
  have hn (y : ℝ) : P {ω | t < scalarInteriorExit X l' u' T ω ∧ X t ω = y} = 0 := by
    have hp : Measurable (S.path t) := ((S.adapted t).mono (ℱ.le t)).measurable
    have h := S.killedLaw_singleton_of_regular N hN hT hlx hxu R hseg ht y
    rw [ScalarStoppedPrefixSDE.killedLaw, Measure.map_apply hp (measurableSet_singleton y),
      Measure.restrict_apply (hp (measurableSet_singleton y)), hPath] at h
    have he : {ω | t < scalarInteriorExit X l' u' T ω ∧ X t ω = y} =
        (F.path x t) ⁻¹' {y} ∩ {ω | t < scalarInteriorExit (F.path x) l' u' T ω} := by
      ext ω
      exact and_comm
    rwa [he]
  rw [ae_iff]
  push Not
  apply measure_mono_null ?_ (measure_union_null (hn l) (hn u))
  intro ω hω
  change τ ω = t at hω
  have hX0 : X 0 ω ∈ Icc l u := by
    change F.path x 0 ω ∈ Icc l u
    rw [F.initial]
    exact hx
  have hτ : τ ω < T := hω ▸ htT
  have halive : t < scalarInteriorExit X l' u' T ω := by
    apply (scalarInteriorExit_survives_iff X l' u' htT ω (F.continuous_path x ω)).2
    intro s hs
    have hs' : s ≤ τ ω := hs.trans_eq hω.symm
    obtain ⟨hsl, hsu⟩ := scalarInteriorExit_bounds_closedStart X l u hT ω
      (F.continuous_path x ω) hX0 hs'
    exact ⟨hl'.trans_le hsl, hsu.trans_lt hu'⟩
  have he := scalarInteriorExit_terminal_closedStart X l u hT ω (F.continuous_path x ω) hX0 hτ
  change X (τ ω) ω = l ∨ X (τ ω) ω = u at he
  rw [hω] at he
  exact he.elim (fun e => Or.inl ⟨halive,e⟩) (fun e => Or.inr ⟨halive,e⟩)

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
