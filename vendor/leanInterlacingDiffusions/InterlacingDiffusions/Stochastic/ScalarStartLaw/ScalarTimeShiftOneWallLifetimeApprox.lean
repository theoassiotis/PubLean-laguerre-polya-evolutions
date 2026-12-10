module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExtendStartKernel
public import InterlacingDiffusions.Stochastic.ScalarOneWallLifetimeUniqueness

/-! Approximation of the actual maximal one-wall law by genuine compact
solutions on a single exhaustion, allowing every start in the half-closed
original state space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}

/-- A common compact approximation, with actual compact reflected
solutions for every start on each chart of one exhaustion. -/
abbrev OneWallLifetimeCharts (a b : ℝ → ℝ) (E : ScalarOneWallExhaustion I isLower wall)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P) :=
  ∀ n (x : Icc (E.lower n) (E.upper n)), CompactScalarOneWallSolution P B hB ℱ hBa hind
    (fun z => Real.sqrt (2*a z)) b isLower (E.lower n) (E.upper n) (fun _ => x.1)

/-- Every common exhaustion supports the original compact source
construction on all its charts and for all compatible starts. -/
theorem exists_oneWallLifetimeCharts_of_bcPlus
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    Nonempty (OneWallLifetimeCharts a b E hB ℱ hBa hind) := by
  have hEx (n : ℕ) (x : Icc (E.lower n) (E.upper n)) := exists_compactScalarOneWallSolution_of_bcPlus
    hB ℱ hBa hind (fun N _ hN => hNull N hN) R isLower _ _ (E.lower_lt_upper n)
    ((E.physical_wall n).symm ▸ D) ((E.physical_wall n).symm ▸ E.chart_subset n)
    L hb hρ hnoise (fun _ => x.1) stronglyMeasurable_const (fun _ => x.property)
  exact ⟨fun n x => (hEx n x).some⟩

variable (C : OneWallLifetimeCharts a b E hB ℱ hBa hind)

open Classical in
/-- The chart process, assigned any harmless value where the chart has
zero lifetime due to a start outside its state space. -/
def oneWallLifetimeChartPath (n : ℕ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if hx : x ∈ Icc (E.lower n) (E.upper n) then (C n ⟨x,hx⟩).path ω t else x

open Classical in
/-- The actual chart clock including the deterministic cap of the
exhaustion. Outside the chart the approximation has zero lifetime. -/
def oneWallLifetimeChartClock (n : ℕ) (x : ℝ) (ω : Ω) : ℝ≥0 :=
  if hx : x ∈ Icc (E.lower n) (E.upper n) then
    scalarOneWallClock E n (fun t ω => (C n ⟨x,hx⟩).path ω t) ω else 0

theorem oneWallLifetimeChartClock_le_horizon (n : ℕ) (x : ℝ) (ω : Ω) :
    oneWallLifetimeChartClock C n x ω ≤ scalarInteriorHorizon n := by
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · simp only [oneWallLifetimeChartClock,dite_eq_left hx,scalarOneWallClock_eq_closedExit]
    exact boundedClosedExitTime_le _ _ _
  · simp only [oneWallLifetimeChartClock,dite_eq_right hx,zero_le]

theorem oneWallLifetimeChartClock_isStoppingTime (n : ℕ) (x : ℝ) :
    IsStoppingTime ℱ (fun ω => (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0)) := by
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · simpa only [oneWallLifetimeChartClock,dite_eq_left hx,scalarOneWallClock] using
      compactScalarOneWallExit_isStoppingTime (C n ⟨x,hx⟩).adapted
        (fun ω => ((C n ⟨x,hx⟩).path ω).continuous) isLower (E.lower n) (E.upper n)
        (scalarInteriorHorizon n)
  · simpa only [oneWallLifetimeChartClock,dite_eq_right hx] using
      isStoppingTime_const ℱ (0 : ℝ≥0)

theorem oneWallLifetimeChartPath_adapted (n : ℕ) (x : ℝ) :
    StronglyAdapted ℱ (oneWallLifetimeChartPath C n x) := by
  intro t
  change StronglyMeasurable[ℱ t] (fun ω => oneWallLifetimeChartPath C n x t ω)
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · simpa only [oneWallLifetimeChartPath,dite_eq_left hx] using (C n ⟨x,hx⟩).adapted t
  · simpa only [oneWallLifetimeChartPath,dite_eq_right hx] using
      (stronglyMeasurable_const : StronglyMeasurable[ℱ t] (fun _ : Ω => x))

theorem oneWallLifetimeChartPath_continuous (n : ℕ) (x : ℝ) (ω : Ω) :
    Continuous (fun t => oneWallLifetimeChartPath C n x t ω) := by
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · simpa only [oneWallLifetimeChartPath,dite_eq_left hx] using ((C n ⟨x,hx⟩).path ω).continuous
  · simpa only [oneWallLifetimeChartPath,dite_eq_right hx] using
      (continuous_const : Continuous (fun _ : ℝ≥0 => x))

private theorem oneWallLifetimeChartSourceCoefficients
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (n : ℕ) :
    LipschitzOnWith L b (Icc (E.lower n) (E.upper n)) ∧
    ContinuousOn (fun x => Real.sqrt (2 * a x)) (Icc (E.lower n) (E.upper n)) ∧
    ∀ x ∈ Icc (E.lower n) (E.upper n), ∀ y ∈ Icc (E.lower n) (E.upper n), x ≠ y →
      (Real.sqrt (2 * a x) - Real.sqrt (2 * a y))^2 ≤ (2 : ℝ) * ρ |x-y| := by
  have hD : ScalarRegularEndpointLimits a b I (if isLower then E.lower n else E.upper n) :=
    (E.physical_wall n).symm ▸ D
  exact hD.compact_coefficients R isLower (E.lower_lt_upper n)
    ((E.physical_wall n).symm ▸ E.chart_subset n) L hb hρ hnoise

/-- The chart clocks are increasing and actual paths agree through the
earlier chart. Starting outside an earlier chart gives a zero clock. -/
theorem oneWallLifetimeChart_consistent
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (x : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂P, oneWallLifetimeChartClock C n x ω ≤ oneWallLifetimeChartClock C m x ω ∧
      ∀ t ≤ oneWallLifetimeChartClock C n x ω,
        oneWallLifetimeChartPath C n x t ω = oneWallLifetimeChartPath C m x t ω := by
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · have hy := E.chart_mono hnm hx
    obtain ⟨hb',_,hσ⟩ := oneWallLifetimeChartSourceCoefficients (E := E) R D L hb hρ hnoise m
    have h := compactScalarOneWall_nested_consistency hnm (C n ⟨x,hx⟩) (C m ⟨x,hy⟩)
      (fun _ => hx) (fun _ => hy) hρ 2 L hσ hb'
    filter_upwards [h] with ω h
    simp only [oneWallLifetimeChartClock,dite_eq_left hx,dite_eq_left hy,oneWallLifetimeChartPath]
    exact ⟨h.1,fun t ht => (h.2 t ht).1⟩
  · apply Eventually.of_forall
    intro ω
    simp only [oneWallLifetimeChartClock,dite_eq_right hx,zero_le,true_and]
    intro t ht
    have he : t = 0 := le_antisymm ht zero_le
    subst t
    by_cases hy : x ∈ Icc (E.lower m) (E.upper m)
    · simp only [oneWallLifetimeChartPath,dite_eq_right hx,dite_eq_left hy,(C m ⟨x,hy⟩).initial]
    · simp only [oneWallLifetimeChartPath,dite_eq_right hx,dite_eq_right hy]

private theorem chartEventuallyOutside (E G : ScalarOneWallExhaustion I isLower wall)
    (n : ℕ) :
    ∃ m, n ≤ m ∧ if isLower then E.cutoff n ≤ G.cutoff m else G.cutoff m ≤ E.cutoff n := by
  obtain ⟨N,hN⟩ := G.covers (E.cutoff n) (E.cutoff_mem n)
  let m := max n N
  have hm := G.ordered N m (le_max_right _ _)
  refine ⟨m,le_max_left _ _,?_⟩
  cases isLower
  · exact hm.trans hN.le
  · exact hN.le.trans hm

/-- The actual source lifetime and path are recovered by one common
exhaustion, even when the source witness uses a start-dependent exhaustion. -/
theorem oneWallLifetimeChart_recovers_source
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    {G : ScalarOneWallExhaustion I isLower wall} {x : ℝ}
    (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b G (fun _ => x)) :
    ∀ᵐ ω ∂P,
      ((⨆ n, (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0)) = F.lifetime ω) ∧
      ∀ n t, t ≤ oneWallLifetimeChartClock C n x ω →
        oneWallLifetimeChartPath C n x t ω = F.path t ω := by
  have h₁ (n : ℕ) : ∀ᵐ ω ∂P,
      (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0) ≤ F.lifetime ω ∧
      ∀ t ≤ oneWallLifetimeChartClock C n x ω,
        oneWallLifetimeChartPath C n x t ω = F.path t ω := by
    by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
    · obtain ⟨m,hm,hm'⟩ := chartEventuallyOutside E G n
      obtain ⟨hb',_,hσ⟩ := oneWallLifetimeChartSourceCoefficients (E := G) R D L hb hρ hnoise m
      have h := compactScalarOneWall_cross_chart_consistency hm hm' (C n ⟨x,hx⟩) (F.compact m)
        (fun _ => hx) (F.initial_mem m) hρ 2 L hσ hb'
      filter_upwards [h,F.path_push_prefix] with ω h hF
      simp only [oneWallLifetimeChartClock,dite_eq_left hx,oneWallLifetimeChartPath]
      exact ⟨(WithTop.coe_le_coe.mpr h.1).trans
        (le_iSup (fun j => (F.clock j ω : WithTop ℝ≥0)) m),
        fun t ht => ((h.2 t ht).1).trans ((hF m t (ht.trans h.1)).1.symm)⟩
    · apply Eventually.of_forall
      intro ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,WithTop.coe_zero,zero_le,true_and,
        oneWallLifetimeChartPath]
      intro t ht
      have ht' : t = 0 := le_antisymm ht zero_le
      simpa only [ht'] using (F.path_initial ω).symm
  have h₂ (m : ℕ) : ∀ᵐ ω ∂P, (F.clock m ω : WithTop ℝ≥0) ≤
      ⨆ n, (oneWallLifetimeChartClock C n x ω : WithTop ℝ≥0) := by
    obtain ⟨n,hn,hn'⟩ := chartEventuallyOutside G E m
    have hx : x ∈ Icc (E.lower n) (E.upper n) := by
      obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
      have h := F.initial_mem m ω₀
      cases isLower
      · exact ⟨hn'.trans h.1,h.2⟩
      · exact ⟨h.1,h.2.trans hn'⟩
    obtain ⟨hb',_,hσ⟩ := oneWallLifetimeChartSourceCoefficients (E := E) R D L hb hρ hnoise n
    have h := compactScalarOneWall_cross_chart_consistency hn hn' (F.compact m) (C n ⟨x,hx⟩)
      (F.initial_mem m) (fun _ => hx) hρ 2 L hσ hb'
    filter_upwards [h] with ω h
    apply le_trans _ (le_iSup (fun j => (oneWallLifetimeChartClock C j x ω : WithTop ℝ≥0)) n)
    simpa only [oneWallLifetimeChartClock,dite_eq_left hx,WithTop.coe_le_coe,
      InterlacingDiffusions.Stochastic.ScalarOneWallFamily.clock] using h.1
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr h₂] with ω h1 h2
  exact ⟨le_antisymm (iSup_le fun n => (h1 n).1) (iSup_le h2),fun n t ht => (h1 n).2 t ht⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}

/-- The actual patched path is jointly measurable even off its surviving
lifetime. Each chart is jointly measurable by continuous sample paths. -/
theorem path_joint_measurable
    {G : ScalarOneWallExhaustion I isLower wall} {σ : ℝ → ℝ} {ξ : Ω → ℝ}
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ b G ξ) :
    Measurable (fun p : ℝ≥0 × Ω => F.path p.1 p.2) := by
  unfold InterlacingDiffusions.Stochastic.ScalarOneWallFamily.path ywLifetimePatch
  apply Measurable.limsup
  intro n
  let f (ω : Ω) (t : ℝ≥0) := (F.compact n).path ω t
  have hf : Measurable f := Measurable.of_eval fun t =>
    (((F.compact n).adapted t).mono (ℱ.le t)).measurable
  have h := measurable_measurablePathEvaluation.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  have hEq : (fun p : ℝ≥0 × Ω => f p.2 p.1) =
      fun p => measurablePathEvaluation (p.1,f p.2) :=
    funext fun p => (measurablePathEvaluation_eq (f p.2) ((F.compact n).path p.2).continuous p.1).symm
  rw [hEq]
  exact h

/-- An ambient measurable observation time can be inserted directly in
the actual patched maximal path. -/
theorem measurable_path_observation
    {G : ScalarOneWallExhaustion I isLower wall} {σ : ℝ → ℝ} {ξ : Ω → ℝ}
    (F : ScalarOneWallFamily P B hB ℱ hBa hind σ b G ξ)
    (q : Ω → ℝ≥0) (hq : Measurable q) : Measurable (fun ω => F.path (q ω) ω) := by
  let f (p : ℝ≥0 × Ω) := F.path p.1 p.2
  let g (ω : Ω) := (q ω,ω)
  have hf : Measurable f := F.path_joint_measurable
  have hg : Measurable g := hq.prodMk measurable_id
  change Measurable (f ∘ g)
  exact hf.comp hg

end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
