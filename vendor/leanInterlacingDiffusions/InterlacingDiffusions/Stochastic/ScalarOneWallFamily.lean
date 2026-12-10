module

public import InterlacingDiffusions.Analysis.ScalarOneWallExhaustion
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorFamily
public import InterlacingDiffusions.Stochastic.CompactScalarRegularWall
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistency

/-! Actual compact reflected continuations form one consistent nested family
on the given Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The nth actual artificial cutoff, capped at the ordinary scalar
exhaustion horizon. -/
def scalarOneWallClock {Ω : Type*} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (E : ScalarOneWallExhaustion I isLower wall) (n : ℕ) (X : ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0 :=
  compactScalarOneWallExit isLower (E.lower n) (E.upper n) X (scalarInteriorHorizon n)

theorem scalarOneWallClock_eq_closedExit {Ω : Type*} {I : Set ℝ}
    {isLower : Bool} {wall : ℝ} (E : ScalarOneWallExhaustion I isLower wall)
    (n : ℕ) (X : ℝ≥0 → Ω → ℝ) :
    scalarOneWallClock E n X =
      boundedClosedExitTime (halfLineSensor (!isLower) (E.cutoff n) X) (scalarInteriorHorizon n) := by
  simp only [scalarOneWallClock, compactScalarOneWallExit, E.artificial_cutoff, halfLineExitClock]

/-- The actual compact producers and the agreement of both processes on
the smaller actual prefix. Initial values have a strict artificial gap. -/
structure ScalarOneWallFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (E : ScalarOneWallExhaustion I isLower wall) (ξ : Ω → ℝ) where
  initial_mem : ∀ n ω, ξ ω ∈ Icc (E.lower n) (E.upper n)
  initial_gap : ∀ n ω, if isLower then ξ ω < E.cutoff n else E.cutoff n < ξ ω
  compact : ∀ n, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower
    (E.lower n) (E.upper n) ξ
  consistent : ∀ n m, n ≤ m → ∀ᵐ ω ∂P,
    scalarOneWallClock E n (fun t ω => (compact n).path ω t) ω ≤
      scalarOneWallClock E m (fun t ω => (compact m).path ω t) ω ∧
    ∀ t ≤ scalarOneWallClock E n (fun t ω => (compact n).path ω t) ω,
      (compact n).path ω t = (compact m).path ω t ∧ (compact n).push ω t = (compact m).push ω t

section Consistency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall} {ξ : Ω → ℝ}

/-- For two nested compact charts, both solutions agree up to the smaller
chart's actual capped exit. The larger chart's actual clock is later.
The comparison uses the larger compact coefficient domain. -/
theorem compactScalarOneWall_cross_chart_consistency
    {G : ScalarOneWallExhaustion I isLower wall} {n m : ℕ} (hnm : n ≤ m)
    (hOutward : if isLower then E.cutoff n ≤ G.cutoff m else G.cutoff m ≤ E.cutoff n)
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower (E.lower n) (E.upper n) ξ)
    (U : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower (G.lower m) (G.upper m) ξ)
    (hξS : ∀ ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (hξU : ∀ ω, ξ ω ∈ Icc (G.lower m) (G.upper m))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ Icc (G.lower m) (G.upper m), ∀ y ∈ Icc (G.lower m) (G.upper m),
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hb : LipschitzOnWith L b (Icc (G.lower m) (G.upper m))) :
    ∀ᵐ ω ∂P, scalarOneWallClock E n (fun t ω => S.path ω t) ω ≤
        scalarOneWallClock G m (fun t ω => U.path ω t) ω ∧
      ∀ t ≤ scalarOneWallClock E n (fun t ω => S.path ω t) ω,
        S.path ω t = U.path ω t ∧ S.push ω t = U.push ω t := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => S.path ω t
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => U.path ω t
  let q := halfLineSensor (!isLower) (E.cutoff n) X
  let r := halfLineSensor (!isLower) (G.cutoff m) Y
  let κ := scalarOneWallClock E n X
  let θ := scalarOneWallClock G m Y
  let w : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ wall
  obtain ⟨A, hAX, hAk⟩ : ∃ A : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower w κ,
      A.path = X ∧ A.push = S.push := by
    cases isLower <;> exact S.prefix_equation (scalarInteriorHorizon n)
  obtain ⟨C, hCY, hCk⟩ : ∃ C : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower w θ,
      C.path = Y ∧ C.push = U.push := by
    cases isLower <;> exact U.prefix_equation (scalarInteriorHorizon m)
  have hNest : Icc (E.lower n) (E.upper n) ⊆ Icc (G.lower m) (G.upper m) := by
    cases isLower
    · exact Icc_subset_Icc hOutward le_rfl
    · exact Icc_subset_Icc le_rfl hOutward
  have hXdom : ∀ᵐ ω ∂P, ∀ t ≤ min (κ ω) (θ ω), A.path t ω ∈ Icc (G.lower m) (G.upper m) := by
    rw [hAX]
    filter_upwards [S.wall_bound] with ω hw t ht
    have h0 : X 0 ω ∈ Icc (E.lower n) (E.upper n) := by simpa only [X, S.initial] using hξS ω
    exact hNest (compactScalarOneWallExit_prefix_mem isLower (E.lower n) (E.upper n)
      (S.path ω).continuous h0 hw (ht.trans (min_le_left _ _)))
  have hYdom : ∀ᵐ ω ∂P, ∀ t ≤ min (κ ω) (θ ω), C.path t ω ∈ Icc (G.lower m) (G.upper m) := by
    rw [hCY]
    filter_upwards [U.wall_bound] with ω hw t ht
    have h0 : Y 0 ω ∈ Icc (G.lower m) (G.upper m) := by simpa only [Y, U.initial] using hξU ω
    exact compactScalarOneWallExit_prefix_mem isLower (G.lower m) (G.upper m)
      (U.path ω).continuous h0 hw (ht.trans (min_le_right _ _))
  have h0 : A.path 0 =ᵐ[P] C.path 0 := by
    rw [hAX, hCY]
    exact Eventually.of_forall fun ω => (S.initial ω).trans (U.initial ω).symm
  have hqc (ω) : Continuous (q · ω) :=
    halfLineSensor_continuous (!isLower) (E.cutoff n) X ω (S.path ω).continuous
  have hrc (ω) : Continuous (r · ω) :=
    halfLineSensor_continuous (!isLower) (G.cutoff m) Y ω (U.path ω).continuous
  have hκ : κ = boundedClosedExitTime q (scalarInteriorHorizon n) :=
    scalarOneWallClock_eq_closedExit E n X
  have hθ : θ = boundedClosedExitTime r (scalarInteriorHorizon m) :=
    scalarOneWallClock_eq_closedExit G m Y
  have h := A.path_push_consistent_of_cutoff_eq C q r
    (scalarInteriorHorizon n) (scalarInteriorHorizon m) hκ hθ
    (halfLineSensor_stronglyAdapted S.adapted _ _) (halfLineSensor_stronglyAdapted U.adapted _ _)
    (Eventually.of_forall hqc) (Eventually.of_forall hrc) hρ K hnoise hXdom hYdom L hb h0
  rw [hAX, hCY, hAk, hCk] at h
  filter_upwards [h] with ω he
  have hle : κ ω ≤ θ ω := by
    by_contra! hlt
    have hcap : κ ω ≤ scalarInteriorHorizon m := by
      rw [hκ]
      exact (boundedClosedExitTime_le _ _ _).trans (scalarInteriorHorizon_monotone hnm)
    have htouch : r (θ ω) ω ≤ 0 := by
      have ht := hlt.trans_le hcap
      rw [hθ] at ht ⊢
      exact boundedClosedExitTime_touch r _ ω (hrc ω) ht
    have hbefore : 0 < q (θ ω) ω := by
      rw [hκ] at hlt
      exact boundedClosedExitTime_before q _ ω _ hlt
    have hxy : X (θ ω) ω = Y (θ ω) ω := (he (θ ω) (le_min hlt.le le_rfl)).1
    have hproj : q (θ ω) ω ≤ r (θ ω) ω := by
      change halfLineSensor (!isLower) (E.cutoff n) X (θ ω) ω ≤
        halfLineSensor (!isLower) (G.cutoff m) Y (θ ω) ω
      cases isLower
      · change X (θ ω) ω - E.cutoff n ≤ Y (θ ω) ω - G.cutoff m
        rw [hxy]
        exact sub_le_sub_left hOutward _
      · change E.cutoff n - X (θ ω) ω ≤ G.cutoff m - Y (θ ω) ω
        rw [hxy]
        exact sub_le_sub_right hOutward _
    exact (not_le_of_gt hbefore) (hproj.trans htouch)
  exact ⟨hle, fun t ht => he t (le_min ht (ht.trans hle))⟩

/-- Consistency of the actual nested charts from one exhaustion. -/
theorem compactScalarOneWall_nested_consistency {n m : ℕ} (hnm : n ≤ m)
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower (E.lower n) (E.upper n) ξ)
    (U : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower (E.lower m) (E.upper m) ξ)
    (hξS : ∀ ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (hξU : ∀ ω, ξ ω ∈ Icc (E.lower m) (E.upper m))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ Icc (E.lower m) (E.upper m), ∀ y ∈ Icc (E.lower m) (E.upper m),
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hb : LipschitzOnWith L b (Icc (E.lower m) (E.upper m))) :
    ∀ᵐ ω ∂P, scalarOneWallClock E n (fun t ω => S.path ω t) ω ≤
        scalarOneWallClock E m (fun t ω => U.path ω t) ω ∧
      ∀ t ≤ scalarOneWallClock E n (fun t ω => S.path ω t) ω,
        S.path ω t = U.path ω t ∧ S.push ω t = U.push ω t :=
  compactScalarOneWall_cross_chart_consistency hnm (E.ordered n m hnm)
    S U hξS hξU hρ K L hnoise hb

end Consistency

/-- Build and compare the actual compact reflected paths under the original
(R), (YW), and selected finite (BC+) endpoint data. The starting state may
be a time-zero measurable state with a strict artificial gap in every chart. -/
theorem exists_scalarOneWallFamily_of_bcPlus
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {isLower : Bool} {wall : ℝ} (D : ScalarRegularEndpointLimits a b I wall)
    (E : ScalarOneWallExhaustion I isLower wall) (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ : ∀ n ω, ξ ω ∈ Icc (E.lower n) (E.upper n))
    (hGap : ∀ n ω, if isLower then ξ ω < E.cutoff n else E.cutoff n < ξ ω) :
    Nonempty (ScalarOneWallFamily P B hB ℱ hBa hind (fun x => Real.sqrt (2 * a x)) b E ξ) := by
  have hD (n) : ScalarRegularEndpointLimits a b I (if isLower then E.lower n else E.upper n) := by
    simpa only [E.physical_wall] using D
  have hDom (n) : Icc (E.lower n) (E.upper n) \ {if isLower then E.lower n else E.upper n} ⊆ I := by
    simpa only [E.physical_wall] using E.chart_subset n
  have hEx (n) := exists_compactScalarOneWallSolution_of_bcPlus hB ℱ hBa hind hnull R
    isLower (E.lower n) (E.upper n) (E.lower_lt_upper n) (hD n) (hDom n) L hb hρ hnoise ξ hξa (hξ n)
  let S (n) := Classical.choice (hEx n)
  refine ⟨⟨hξ, hGap, S, fun n m hnm => ?_⟩⟩
  obtain ⟨hb', _, hσ⟩ := (hD m).compact_coefficients R isLower (E.lower_lt_upper m)
    (hDom m) L hb hρ hnoise
  exact compactScalarOneWall_nested_consistency hnm (S n) (S m) (hξ n) (hξ m) hρ 2 L hσ hb'

end InterlacingDiffusions.Stochastic
