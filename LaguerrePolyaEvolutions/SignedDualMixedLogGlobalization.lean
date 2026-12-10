module

public import GLNSpde.Finite.LogDoobGlobalMarkov

/-! Global continuous paths from a coherent family on the original Gaussian
experiment. The exact clipped marginals give the transfer of natural-past
tests without a Markov or diffusion assumption on the family. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open GLNSpde GLNSpde.Draft
open scoped NNReal ENNReal

namespace LaguerrePolyaEvolutions

variable {n : ℕ}

private theorem consistent_constructedLogStoppedLaws (θ : ℝ) (x : Fin n → ℝ)
    (Q : Time → Measure (ConstructedLogBrownianSpace n))
    (hQ : ∀ {s T : Time}, s ≤ T → ∀ {A : Set (ConstructedLogBrownianSpace n)},
      MeasurableSet[constructedLogBrownianFiltration n s] A → Q s A = Q T A)
    {s T : Time} (hsT : s ≤ T) :
    ((Q T).map (constructedLogStoppedPath θ x T)).map (clipContinuousPath s) =
      (Q s).map (constructedLogStoppedPath θ x s) := by
  rw [Measure.map_map (clipContinuousPath_continuous s).measurable
    (measurable_constructedLogStoppedPath θ x T)]
  have he : clipContinuousPath s ∘ constructedLogStoppedPath θ x T =
      constructedLogStoppedPath θ x s := funext (clip_constructedLogStoppedPath θ x hsT)
  rw [he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_constructedLogStoppedPath θ x s) hA,
    Measure.map_apply (measurable_constructedLogStoppedPath θ x s) hA]
  exact (hQ hsT ((measurable_constructedLogStoppedPath_past θ x s) hA)).symm

/-- Consistent original-filtration horizon probabilities give one continuous
row path law with exact marginals at all real times and the same simultaneous
state property. -/
theorem exists_constructedGlobalLogPathLaw_of_consistent (θ : ℝ) (x : Fin n → ℝ)
    (Q : Time → Measure (ConstructedLogBrownianSpace n))
    [∀ T, IsProbabilityMeasure (Q T)]
    (hQ : ∀ {s T : Time}, s ≤ T → ∀ {A : Set (ConstructedLogBrownianSpace n)},
      MeasurableSet[constructedLogBrownianFiltration n s] A → Q s A = Q T A)
    (Φ : Time → (Fin n → ℝ) → Prop)
    (hΦm : ∀ T : Time, MeasurableSet {p : LogRowPath n | ∀ t ≤ T, Φ t (p t)})
    (hΦ : ∀ T : Time, ∀ᵐ ω ∂Q T, ∀ t ≤ T, Φ t (constructedIndependentLogBrownianPath θ x ω t)) :
    ∃ μ : Measure (LogRowPath n), IsProbabilityMeasure μ ∧
      (∀ T : Time, μ.map (clipContinuousPath T) =
        (Q T).map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x)) ∧
      ∀ᵐ p ∂μ, ∀ t, Φ t (p t) := by
  let ν (k : ℕ) := (Q (k : Time)).map (constructedLogStoppedPath θ x k)
  let (k : ℕ) : IsProbabilityMeasure (ν k) := by
    dsimp [ν]
    infer_instance
  have hν (k m : ℕ) (hkm : k ≤ m) : (ν m).map (clipContinuousPath k) = ν k :=
    consistent_constructedLogStoppedLaws θ x Q hQ (by exact_mod_cast hkm)
  have hg (k : ℕ) : ∀ᵐ p ∂ν k, ∀ t ≤ (k : Time), Φ t (p t) := by
    apply (ae_map_iff (measurable_constructedLogStoppedPath θ x k).aemeasurable (hΦm k)).mpr
    filter_upwards [hΦ k] with ω hω
    intro t ht
    simpa only [constructedLogStoppedPath, clipContinuousPath_apply, min_eq_left ht] using hω t ht
  obtain ⟨μ, hμ, hm, hgμ⟩ := exists_globalContinuousPathLaw_property ν hν Φ hg
  refine ⟨μ, hμ, ?_, hgμ⟩
  intro T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  have h := congrArg (fun ρ : Measure (LogRowPath n) => ρ.map (clipContinuousPath T)) (hm k)
  have he : clipContinuousPath T ∘ clipContinuousPath (E := Fin n → ℝ) k = clipContinuousPath T := by
    funext p
    rw [Function.comp_apply, clipContinuousPath_comp, min_eq_left hk]
  change (μ.map (clipContinuousPath k)).map (clipContinuousPath T) =
    ((Q (k : Time)).map (constructedLogStoppedPath θ x k)).map (clipContinuousPath T) at h
  rw [Measure.map_map (clipContinuousPath_continuous T).measurable (clipContinuousPath_continuous k).measurable,
    he, consistent_constructedLogStoppedLaws θ x Q hQ hk] at h
  exact h

/-- An exact clipped marginal identifies the whole natural-past trimmed
measure with that of the original finite-horizon experiment. -/
theorem constructedGlobalLogPathLaw_trim_of_clipped (θ : ℝ) (x : Fin n → ℝ) (T : Time)
    {μ : Measure (LogRowPath n)} {ν : Measure (ConstructedLogBrownianSpace n)}
    (hclip : μ.map (clipContinuousPath T) =
      ν.map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x)) :
    μ.trim ((logRowPathNaturalFiltration n).le T) =
      (ν.map (constructedIndependentLogBrownianPath θ x)).trim
        ((logRowPathNaturalFiltration n).le T) := by
  have hc : Measurable (clipContinuousPath (E := Fin n → ℝ) T) :=
    (clipContinuousPath_continuous T).measurable
  have hmap : μ.map (clipContinuousPath T) =
      (ν.map (constructedIndependentLogBrownianPath θ x)).map (clipContinuousPath T) := by
    rw [Measure.map_map hc (constructedIndependentLogBrownianPath_measurable θ x)]
    exact hclip
  apply @Measure.ext (LogRowPath n) (logRowPathNaturalFiltration n T)
  intro A hA
  rw [trim_measurableSet_eq ((logRowPathNaturalFiltration n).le T) hA,
    trim_measurableSet_eq ((logRowPathNaturalFiltration n).le T) hA]
  rw [logRowPathNaturalFiltration_apply] at hA
  rcases hA with ⟨B, hB, rfl⟩
  rw [← Measure.map_apply hc hB, ← Measure.map_apply hc hB, hmap]

/-- A natural-past event has exactly the measure of its reference pullback. -/
theorem constructedGlobalLogPathLaw_apply_of_clipped (θ : ℝ) (x : Fin n → ℝ) (T : Time)
    {μ : Measure (LogRowPath n)} {ν : Measure (ConstructedLogBrownianSpace n)}
    (hclip : μ.map (clipContinuousPath T) =
      ν.map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x))
    {A : Set (LogRowPath n)} (hA : MeasurableSet[logRowPathNaturalFiltration n T] A) :
    μ A = ν ((constructedIndependentLogBrownianPath θ x) ⁻¹' A) := by
  have hm := (logRowPathNaturalFiltration n).le T
  have hA' := hm A hA
  rw [← Measure.map_apply (constructedIndependentLogBrownianPath_measurable θ x) hA',
    ← trim_measurableSet_eq hm hA, ← trim_measurableSet_eq hm hA,
    constructedGlobalLogPathLaw_trim_of_clipped θ x T hclip]

/-- The global row has the deterministic start of its reference paths. -/
theorem constructedGlobalLogPathLaw_initial_of_clipped (θ : ℝ) (x : Fin n → ℝ) (T : Time)
    {μ : Measure (LogRowPath n)} {ν : Measure (ConstructedLogBrownianSpace n)}
    (hclip : μ.map (clipContinuousPath T) =
      ν.map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x)) :
    ∀ᵐ p ∂μ, p 0 = x := by
  let A := {p : LogRowPath n | p 0 ≠ x}
  have hE : Measurable[logRowPathNaturalFiltration n T] (fun p : LogRowPath n => p 0) :=
    ((logRowPathNaturalFiltration_adapted (n := n) 0).mono
      ((logRowPathNaturalFiltration n).mono (show (0 : Time) ≤ T from bot_le))).measurable
  have hA : MeasurableSet[logRowPathNaturalFiltration n T] A :=
    (measurableSet_eq_fun hE measurable_const).compl
  have hpre : (constructedIndependentLogBrownianPath θ x) ⁻¹' A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact hω (constructedIndependentLogBrownian_zero θ x ω)
  rw [ae_iff]
  change μ A = 0
  rw [constructedGlobalLogPathLaw_apply_of_clipped θ x T hclip hA, hpre, measure_empty]

/-- A strongly natural-past measurable functional has exactly its original
reference-model expectation. -/
theorem constructedGlobalLogPathLaw_integral_of_clipped {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (θ : ℝ) (x : Fin n → ℝ) (T : Time)
    {μ : Measure (LogRowPath n)} {ν : Measure (ConstructedLogBrownianSpace n)}
    (hclip : μ.map (clipContinuousPath T) =
      ν.map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x))
    {H : LogRowPath n → V} (hH : StronglyMeasurable[logRowPathNaturalFiltration n T] H) :
    (∫ p, H p ∂μ) = ∫ ω, H (constructedIndependentLogBrownianPath θ x ω) ∂ν := by
  let hm := (logRowPathNaturalFiltration n).le T
  let R := ν.map (constructedIndependentLogBrownianPath θ x)
  calc
    (∫ p, H p ∂μ) = ∫ p, H p ∂μ.trim hm := integral_trim hm hH
    _ = ∫ p, H p ∂R.trim hm := by
      rw [constructedGlobalLogPathLaw_trim_of_clipped θ x T hclip]
    _ = ∫ p, H p ∂R := (integral_trim hm hH).symm
    _ = _ := integral_map (constructedIndependentLogBrownianPath_measurable θ x).aemeasurable
      (hH.mono hm).aestronglyMeasurable

/-- The same integral transfer with the original natural-past test event. -/
theorem constructedGlobalLogPathLaw_setIntegral_of_clipped {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (θ : ℝ) (x : Fin n → ℝ) (T : Time)
    {μ : Measure (LogRowPath n)} {ν : Measure (ConstructedLogBrownianSpace n)}
    (hclip : μ.map (clipContinuousPath T) =
      ν.map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x))
    {A : Set (LogRowPath n)} (hA : MeasurableSet[logRowPathNaturalFiltration n T] A)
    {H : LogRowPath n → V} (hH : StronglyMeasurable[logRowPathNaturalFiltration n T] H) :
    (∫ p in A, H p ∂μ) =
      ∫ ω in (constructedIndependentLogBrownianPath θ x) ⁻¹' A,
        H (constructedIndependentLogBrownianPath θ x ω) ∂ν := by
  classical
  have hAm := (logRowPathNaturalFiltration n).le T A hA
  have hAp := (constructedIndependentLogBrownianPath_measurable θ x) hAm
  rw [← integral_indicator hAm, ← integral_indicator hAp]
  exact constructedGlobalLogPathLaw_integral_of_clipped θ x T hclip (hH.indicator hA)

/-- Integrability of a strongly natural-past measurable test transfers in
both directions between the same two realizations. -/
theorem constructedGlobalLogPathLaw_integrable_iff_of_clipped {V : Type*}
    [NormedAddCommGroup V] (θ : ℝ) (x : Fin n → ℝ) (T : Time)
    {μ : Measure (LogRowPath n)} {ν : Measure (ConstructedLogBrownianSpace n)}
    (hclip : μ.map (clipContinuousPath T) =
      ν.map (clipContinuousPath T ∘ constructedIndependentLogBrownianPath θ x))
    {H : LogRowPath n → V} (hH : StronglyMeasurable[logRowPathNaturalFiltration n T] H) :
    Integrable H μ ↔ Integrable (H ∘ constructedIndependentLogBrownianPath θ x) ν := by
  let hm := (logRowPathNaturalFiltration n).le T
  let R := ν.map (constructedIndependentLogBrownianPath θ x)
  have ht (ρ : Measure (LogRowPath n)) : Integrable H ρ ↔ Integrable H (ρ.trim hm) :=
    ⟨fun h => h.trim hm hH, integrable_of_integrable_trim hm⟩
  rw [ht μ, constructedGlobalLogPathLaw_trim_of_clipped θ x T hclip, ← ht R]
  exact integrable_map_measure (hH.mono hm).aestronglyMeasurable
    (constructedIndependentLogBrownianPath_measurable θ x).aemeasurable

end LaguerrePolyaEvolutions
