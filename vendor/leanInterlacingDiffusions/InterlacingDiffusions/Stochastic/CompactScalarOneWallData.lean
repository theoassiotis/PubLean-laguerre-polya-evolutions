module

public import InterlacingDiffusions.Stochastic.OneWallHalfLineData
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit

/-! A fixed scalar reflecting wall and the literal artificial exit at the
opposite end of a compact interval. The physical wall can be the initial state. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The actual lower or upper reflecting wall, constant in time and sample. -/
def compactScalarOneWall {Ω : Type*} (isLower : Bool) (l u : ℝ) :
    Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ (if isLower then l else u)

/-- The opposite artificial cutoff is a first hit, with a deterministic time
cap. The orientation is opposite that of the reflecting endpoint. -/
def compactScalarOneWallExit {Ω : Type*} (isLower : Bool) (l u : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  halfLineExitClock (!isLower) (if isLower then u else l) X T

/-- The actual first hit of the opposite compact cutoff. -/
def compactScalarOneWallLifetime {Ω : Type*} (isLower : Bool) (l u : ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  halfLineLifetime (!isLower) (if isLower then u else l) X

/-- A common continuous path and normalized push give all capped original
one-wall equations. Each certificate uses the same path and push. -/
structure CompactScalarOneWallSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (isLower : Bool) (l u : ℝ) (ξ : Ω → ℝ) where
  path : Ω → C(ℝ≥0, ℝ)
  push : Ω → StieltjesFunction ℝ≥0
  adapted : StronglyAdapted ℱ (fun t ω => path ω t)
  initial : ∀ ω, path ω 0 = ξ ω
  push_adapted : StronglyAdapted ℱ (fun t ω => push ω t)
  push_continuous : ∀ ω, Continuous (push ω)
  push_zero : ∀ ω, push ω 0 = 0
  wall_bound : ∀ᵐ ω ∂P, ∀ t,
    if isLower then l ≤ path ω t else path ω t ≤ u
  contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(push ω).measure,
    path ω t = (if isLower then l else u)
  prefix_equation : ∀ T : ℝ≥0,
    ∃ R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower
        (compactScalarOneWall isLower l u)
        (compactScalarOneWallExit isLower l u (fun t ω => path ω t) T),
      R.path = (fun t ω => path ω t) ∧ R.push = push

/-- Strong adaptedness of the detector follows directly from the strong
adaptedness of the state. -/
theorem halfLineSensor_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (right : Bool) (c : ℝ) :
    StronglyAdapted ℱ (halfLineSensor right c X) := by
  cases right
  · exact fun t => stronglyMeasurable_const.sub (hX t)
  · exact fun t => (hX t).sub stronglyMeasurable_const

/-- The actual capped cutoff of the continuous adapted path is a stopping
time of the original filtration. -/
theorem compactScalarOneWallExit_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (X · ω))
    (isLower : Bool) (l u : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (compactScalarOneWallExit isLower l u X T ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
    (halfLineSensor_stronglyAdapted hXa _ _) (fun ω => halfLineSensor_continuous _ _ X ω (hXc ω)) T

/-- The capped clock is exactly the minimum of the actual first hit and the
time cap, including when the cutoff is never reached. -/
theorem compactScalarOneWallExit_eq_min_lifetime {Ω : Type*} (isLower : Bool) (l u : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    (compactScalarOneWallExit isLower l u X T ω : WithTop ℝ≥0) =
      min (T : WithTop ℝ≥0) (compactScalarOneWallLifetime isLower l u X ω) := by
  let right := !isLower
  let c := if isLower then u else l
  apply le_antisymm
  · exact le_min (WithTop.coe_le_coe.mpr (halfLineExitClock_le right c X T ω))
      (halfLineExitClock_le_lifetime right c X T ω)
  · let A : Set ℝ≥0 := {t | t ≤ T ∧ halfLineSensor right c X t ω ≤ 0} ∪ {T}
    change min (T : WithTop ℝ≥0) (halfLineLifetime right c X ω) ≤ (↑(sInf A) : WithTop ℝ≥0)
    rw [WithTop.coe_sInf' (show A.Nonempty from ⟨T, Or.inr (mem_singleton T)⟩)
      (show BddBelow A from ⟨0, fun _ _ => bot_le⟩)]
    apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    rcases hs with hs | hs
    · exact (min_le_right _ _).trans (sInf_le ⟨s, hs.2, rfl⟩)
    · rw [mem_singleton_iff.mp hs]
      exact min_le_left _ _

/-- The true uncapped artificial exit is a stopping time on the same basis. -/
theorem compactScalarOneWallLifetime_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (X · ω))
    (isLower : Bool) (l u : ℝ) :
    IsStoppingTime ℱ (compactScalarOneWallLifetime isLower l u X) := by
  intro s
  let T : ℝ≥0 := s + 1
  have hsT : ¬ (T : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := by
    rw [WithTop.coe_le_coe]
    exact not_le_of_gt (lt_add_of_pos_right s zero_lt_one)
  have he : {ω | compactScalarOneWallLifetime isLower l u X ω ≤ (s : WithTop ℝ≥0)} =
      {ω | (compactScalarOneWallExit isLower l u X T ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, compactScalarOneWallExit_eq_min_lifetime, min_le_iff, hsT, false_or]
  rw [he]
  exact compactScalarOneWallExit_isStoppingTime hXa hXc isLower l u T s

/-- Compact state-domain membership through the exact capped artificial
cutoff, including its terminal time. -/
theorem compactScalarOneWallExit_prefix_mem {Ω : Type*} (isLower : Bool) (l u : ℝ)
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hXc : Continuous (X · ω))
    (h0 : X 0 ω ∈ Icc l u)
    (hWall : ∀ t, if isLower then l ≤ X t ω else X t ω ≤ u)
    {T t : ℝ≥0} (ht : t ≤ compactScalarOneWallExit isLower l u X T ω) :
    X t ω ∈ Icc l u := by
  cases isLower
  · exact ⟨halfLineExitClock_prefix_mem true l X ω T hXc h0.1 t ht, hWall t⟩
  · exact ⟨hWall t, halfLineExitClock_prefix_mem false u X ω T hXc h0.2 t ht⟩

/-- The artificial exit is positive whenever its initial gap is strict.
Starting at the reflecting endpoint is permitted. -/
theorem compactScalarOneWallLifetime_pos {Ω : Type*} (isLower : Bool) (l u : ℝ)
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hXc : Continuous (X · ω))
    (h0 : if isLower then X 0 ω < u else l < X 0 ω) :
    0 < compactScalarOneWallLifetime isLower l u X ω := by
  cases isLower
  · exact halfLineLifetime_pos true l X ω hXc (sub_pos.mpr h0)
  · exact halfLineLifetime_pos false u X ω hXc (sub_pos.mpr h0)

end InterlacingDiffusions.Stochastic
