module

public import InterlacingDiffusions.Stochastic.CompactScalarRegularWall
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistency
public import InterlacingDiffusions.Analysis.ScalarDiffusionStoppedUniqueness

/-! Same-basis uniqueness for the literal compact reflecting continuation.
The paths, single pushes and artificial cutoff agree. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ} {ξ : Ω → ℝ}

/-- Two original-coefficient compact continuations started from the same
state on the same Brownian basis have the same literal capped exit and
agree in their actual path and push through it. -/
theorem CompactScalarOneWallSolution.path_push_unique_capped
    (S U : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) (T : ℝ≥0)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hb : LipschitzOnWith L b (Icc l u)) :
    ∀ᵐ ω ∂P,
      compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω =
        compactScalarOneWallExit isLower l u (fun t ω => U.path ω t) T ω ∧
      ∀ t ≤ compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω,
        S.path ω t = U.path ω t ∧ S.push ω t = U.push ω t := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => S.path ω t
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => U.path ω t
  let right := !isLower
  let c := if isLower then u else l
  let q := halfLineSensor right c X
  let r := halfLineSensor right c Y
  let κ := compactScalarOneWallExit isLower l u X T
  let θ := compactScalarOneWallExit isLower l u Y T
  obtain ⟨S₀, hSX, hSk⟩ := S.prefix_equation T
  obtain ⟨U₀, hUY, hUk⟩ := U.prefix_equation T
  have hSdom : ∀ᵐ ω ∂P, ∀ t ≤ min (κ ω) (θ ω), S₀.path t ω ∈ Icc l u := by
    rw [hSX]
    filter_upwards [S.wall_bound] with ω hw t ht
    have h0 : X 0 ω ∈ Icc l u := by simpa only [X, S.initial] using hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u
      (S.path ω).continuous h0 hw (ht.trans (min_le_left _ _))
  have hUdom : ∀ᵐ ω ∂P, ∀ t ≤ min (κ ω) (θ ω), U₀.path t ω ∈ Icc l u := by
    rw [hUY]
    filter_upwards [U.wall_bound] with ω hw t ht
    have h0 : Y 0 ω ∈ Icc l u := by simpa only [Y, U.initial] using hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u
      (U.path ω).continuous h0 hw (ht.trans (min_le_right _ _))
  have hinit : S₀.path 0 =ᵐ[P] U₀.path 0 := by
    rw [hSX, hUY]
    exact Eventually.of_forall fun ω => (S.initial ω).trans (U.initial ω).symm
  have hqc (ω) : Continuous (q · ω) := halfLineSensor_continuous right c X ω (S.path ω).continuous
  have hrc (ω) : Continuous (r · ω) := halfLineSensor_continuous right c Y ω (U.path ω).continuous
  have h := S₀.path_push_consistent_of_cutoff_eq U₀ q r T T rfl rfl
    (halfLineSensor_stronglyAdapted S.adapted right c)
    (halfLineSensor_stronglyAdapted U.adapted right c) (Eventually.of_forall hqc)
    (Eventually.of_forall hrc) hρ K hnoise hSdom hUdom L hb hinit
  rw [hSX, hUY, hSk, hUk] at h
  filter_upwards [h] with ω hω
  have hclock : κ ω = θ ω := by
    apply scalar_closedExit_eq_of_shared_prefix q r T ω (hqc ω) (hrc ω)
    intro t ht
    have ht' : t ≤ min (κ ω) (θ ω) := ht
    have hp : X t ω = Y t ω := (hω t ht').1
    change halfLineSensor right c X t ω = halfLineSensor right c Y t ω
    cases isLower <;> simp [right, halfLineSensor, hp]
  refine ⟨hclock, fun t ht => hω t ?_⟩
  change t ≤ min (κ ω) (θ ω)
  exact le_min ht (ht.trans hclock.le)

/-- Same-basis path and push uniqueness holds through every finite time at
or before the true artificial cutoff. The two true cutoff times coincide. -/
theorem CompactScalarOneWallSolution.path_push_unique
    (S U : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc l u)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hb : LipschitzOnWith L b (Icc l u)) :
    ∀ᵐ ω ∂P,
      compactScalarOneWallLifetime isLower l u (fun t ω => S.path ω t) ω =
        compactScalarOneWallLifetime isLower l u (fun t ω => U.path ω t) ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
          compactScalarOneWallLifetime isLower l u (fun t ω => S.path ω t) ω →
        S.path ω t = U.path ω t ∧ S.push ω t = U.push ω t := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => S.path_push_unique_capped U hξ (n : ℝ≥0) hρ K L hnoise hb)]
    with ω hω
  let τS := compactScalarOneWallLifetime isLower l u (fun t ω => S.path ω t) ω
  let τU := compactScalarOneWallLifetime isLower l u (fun t ω => U.path ω t) ω
  have hmin (n : ℕ) : min ((n : ℝ≥0) : WithTop ℝ≥0) τS =
      min ((n : ℝ≥0) : WithTop ℝ≥0) τU := by
    simpa only [compactScalarOneWallExit_eq_min_lifetime, τS, τU] using
      congrArg (fun z : ℝ≥0 => (z : WithTop ℝ≥0)) (hω n).1
  have hsep {x y : WithTop ℝ≥0}
      (he : ∀ n : ℕ, min ((n : ℝ≥0) : WithTop ℝ≥0) x =
        min ((n : ℝ≥0) : WithTop ℝ≥0) y) : x ≤ y := by
    by_contra! hyx
    have hyt : y ≠ ⊤ := ne_top_of_lt hyx
    lift y to ℝ≥0 using hyt with t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hn' : (t : WithTop ℝ≥0) < ((n : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.mpr hn
    have h := he n
    rw [min_eq_right hn'.le] at h
    exact (ne_of_gt (lt_min hn' hyx)) h
  refine ⟨le_antisymm (hsep hmin) (hsep fun n => (hmin n).symm), ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  apply (hω n).2 t
  apply WithTop.coe_le_coe.mp
  rw [compactScalarOneWallExit_eq_min_lifetime]
  exact le_min (WithTop.coe_le_coe.mpr hn) ht

end InterlacingDiffusions.Stochastic
