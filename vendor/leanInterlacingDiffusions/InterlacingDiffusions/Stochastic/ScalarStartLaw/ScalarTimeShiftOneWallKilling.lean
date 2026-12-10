module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallOneWallComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftHalfLinePath

/-! Live observations of an actual compact one-wall diffusion, with the
first hit of the opposite artificial endpoint as its lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A compact interval containing the physical reflecting endpoint
in its interior and retaining the exact artificial cutoff. -/
def oneWallGuardLower (isLower : Bool) (l : ℝ) : ℝ := if isLower then l-1 else l

def oneWallGuardUpper (isLower : Bool) (u : ℝ) : ℝ := if isLower then u else u+1

/-- On the actual bounded chart the compact exit through the guard
is exactly the artificial one-wall exit. -/
theorem compactScalarOneWallExit_eq_guarded {Ω : Type*} (isLower : Bool) (l u : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (hmem : ∀ s ≤ T, X s ω ∈ Icc l u) :
    compactScalarOneWallExit isLower l u X T ω =
      scalarInteriorExit X (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω := by
  apply boundedClosedExitTime_eq_of_prefix
  · exact halfLineSensor_continuous _ _ X ω hc
  · exact scalarInteriorSensor_continuous _ _ _ ω hc
  · intro s hs
    have hm := hmem s (hs.trans (halfLineExitClock_le _ _ _ T ω))
    have hl : l ≤ X s ω := hm.1
    have hu : X s ω ≤ u := hm.2
    cases isLower
    · change X s ω - l ≤ 0 ↔ min (X s ω-l) (u+1-X s ω) ≤ 0
      rw [min_le_iff]
      have h : ¬u+1-X s ω ≤ 0 := by linarith only [hu]
      simp only [h,or_false]
    · change u-X s ω ≤ 0 ↔ min (X s ω-(l-1)) (u-X s ω) ≤ 0
      rw [min_le_iff]
      have h : ¬X s ω-(l-1) ≤ 0 := by linarith only [hl]
      simp only [h,false_or]

/-- At any observation strictly before the cap, survival in the capped
chart is exactly survival of the actual uncapped lifetime. -/
theorem compactScalarOneWallExit_lt_iff_lifetime {Ω : Type*} (isLower : Bool) (l u : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) (ht : t < T) :
    t < compactScalarOneWallExit isLower l u X T ω ↔
      (t : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower l u X ω := by
  refine (show t < compactScalarOneWallExit isLower l u X T ω ↔
    (t : WithTop ℝ≥0) < ↑(compactScalarOneWallExit isLower l u X T ω) from
      WithTop.coe_lt_coe.symm).trans ?_
  rw [compactScalarOneWallExit_eq_min_lifetime,lt_min_iff]
  simp only [WithTop.coe_lt_coe.mpr ht,true_and]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b σe be : ℝ → ℝ} {hσe : Continuous σe} {l u : ℝ} {isLower : Bool} {T : ℝ≥0}

/-- The literal killed observation law of the provided compact one-wall
solutions, indexed by the complete initial chart and elapsed time. -/
def compactScalarOneWallKernel
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (x : Icc l u) (t : ℝ≥0) : Measure ℝ :=
  Measure.map (fun ω => (F x).path ω t)
    (P.restrict {ω | (t : WithTop ℝ≥0) <
      compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω})

theorem compactScalarOneWallKernel_eq_guarded
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (Z : ∀ x : Icc l u, FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe l u T (fun _ => x.1))
    (hlu : l ≤ u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (hσeq : ∀ z ∈ Icc l u, σe z = σ z) (hbeq : ∀ z ∈ Icc l u, be z = b z)
    (x : Icc l u) (t : ℝ≥0) (ht : t < T) :
    compactScalarOneWallKernel F x t =
      Measure.map ((Z x).solution.path t)
        (P.restrict {ω | t < scalarInteriorExit (Z x).solution.path
          (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω}) := by
  let Y := fun s ω => (F x).path ω s
  let W := (Z x).solution.path
  let A := {ω | (t : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower l u Y ω}
  let D := {ω | t < scalarInteriorExit W (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω}
  have hCompare := compactScalarOneWall_agrees_fixedWallPicardPrefix (F x) (Z x)
    (fun _ => x.property) hlu Lσ Lb hσ hb hσeq hbeq
  have heq : A =ᵐ[P] D := by
    filter_upwards [hCompare] with ω h
    have hg := compactScalarOneWallExit_eq_guarded isLower l u W T ω
      ((Z x).continuous_path ω) (fun s _ => (Z x).path_mem ω s)
    have hc := h.1.trans hg
    change ((t : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower l u Y ω) =
      (t < scalarInteriorExit W (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω)
    have hc' : compactScalarOneWallExit isLower l u Y T ω =
        scalarInteriorExit W (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω := hc
    rw [← hc']
    exact propext (compactScalarOneWallExit_lt_iff_lifetime isLower l u Y T t ω ht).symm
  have hτ := compactScalarOneWallLifetime_isStoppingTime (F x).adapted
    (fun ω => ((F x).path ω).continuous) isLower l u
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
  change Measure.map (Y t) (P.restrict A) = Measure.map (W t) (P.restrict D)
  rw [← Measure.restrict_congr_set heq]
  apply Measure.map_congr
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [hCompare] with ω h hω
  have hlt := (compactScalarOneWallExit_lt_iff_lifetime isLower l u Y T t ω ht).mpr hω
  exact h.2 t hlt.le

/-- Capping the path values beyond the observation horizon preserves the
whole original killed observation at any earlier time. -/
theorem compactScalarOneWallKernel_eq_guarded_capped
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (Z : ∀ x : Icc l u, FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe l u T (fun _ => x.1))
    (hlu : l ≤ u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (hσeq : ∀ z ∈ Icc l u, σe z = σ z) (hbeq : ∀ z ∈ Icc l u, be z = b z)
    (x : Icc l u) (t : ℝ≥0) (ht : t < T) :
    compactScalarOneWallKernel F x t =
      Measure.map ((Z x).solution.path (min t T))
        (P.restrict {ω | t < scalarInteriorExit (fun s => (Z x).solution.path (min s T))
          (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω}) := by
  rw [compactScalarOneWallKernel_eq_guarded F Z hlu Lσ Lb hσ hb hσeq hbeq x t ht,
    min_eq_left ht.le]
  have hClock (ω : Ω) :
      scalarInteriorExit (fun s => (Z x).solution.path (min s T))
        (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω =
      scalarInteriorExit (Z x).solution.path
        (oneWallGuardLower isLower l) (oneWallGuardUpper isLower u) T ω := by
    apply boundedClosedExitTime_eq_of_prefix
    · exact scalarInteriorSensor_continuous _ _ _ ω
        (((Z x).continuous_path ω).comp (continuous_id.min continuous_const))
    · exact scalarInteriorSensor_continuous _ _ _ ω ((Z x).continuous_path ω)
    · intro s hs
      have hs' : s ≤ T := hs.trans (boundedClosedExitTime_le _ _ _)
      simp only [scalarInteriorSensor,min_eq_left hs']
  simp only [hClock]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
