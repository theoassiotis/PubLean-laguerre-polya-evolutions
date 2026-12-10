module

public import InterlacingDiffusions.Stochastic.OneWallGlobalStieltjes
public import InterlacingDiffusions.Stochastic.FullMeasureTrace
import Mathlib.Tactic

/-! Construct actual adapted Stieltjes regulator versions under the original
null-set-at-time-zero condition. The canonical raw regulator is retained on a
measurable full event and zero elsewhere, with global contact even outside
that event. No measurability into the bundled Stieltjes space is claimed. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- Construct an actual adapted Stieltjes representative from a canonical
all-time raw representative and its global contact support. -/
theorem exists_adapted_stieltjes_representative
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (K X w : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (k : Ω → StieltjesFunction ℝ≥0)
    (hkc : ∀ ω, Continuous (k ω)) (hk0 : ∀ ω, k ω 0 = 0)
    (hkeq : ∀ᵐ ω ∂P, ∀ t, k ω t = K t ω)
    (hcontact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(k ω).measure, X t ω = w t ω) :
    ∃ k' : Ω → StieltjesFunction ℝ≥0,
      (∀ ω, Continuous (k' ω)) ∧ (∀ ω, k' ω 0 = 0) ∧
      StronglyAdapted ℱ (fun t ω => k' ω t) ∧
      (∀ᵐ ω ∂P, ∀ t, k' ω t = K t ω) ∧
      ∀ ω, ∀ᵐ t ∂(k' ω).measure, X t ω = w t ω := by
  classical
  obtain ⟨G, hG, hfull, hprops⟩ := exists_measurable_full_set (hkeq.and hcontact)
  have hGc0 : MeasurableSet[ℱ 0] Gᶜ := hnull Gᶜ hG.compl (by
    change P {ω | ω ∉ G} = 0
    exact ae_iff.mp hfull)
  have hG0 : MeasurableSet[ℱ 0] G := by simpa only [compl_compl] using hGc0.compl
  let k' : Ω → StieltjesFunction ℝ≥0 := fun ω => if ω ∈ G then k ω else 0
  refine ⟨k', ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    by_cases hω : ω ∈ G
    · simpa only [k', ite_eq_left hω] using hkc ω
    · have he : (fun t => k' ω t) = (fun _ : ℝ≥0 => (0 : ℝ)) := by
        funext t
        simp only [k', ite_eq_right hω, StieltjesFunction.zero_apply]
      change Continuous (fun t => k' ω t)
      rw [he]
      exact continuous_const
  · intro ω
    by_cases hω : ω ∈ G
    · simpa only [k', ite_eq_left hω] using hk0 ω
    · simp only [k', ite_eq_right hω, StieltjesFunction.zero_apply]
  · intro t
    have he : (fun ω => k' ω t) = (fun ω => if ω ∈ G then K t ω else 0) := by
      funext ω
      by_cases hω : ω ∈ G
      · simpa only [k', ite_eq_left hω] using (hprops ω hω).1 t
      · simp only [k', ite_eq_right hω, StieltjesFunction.zero_apply]
    change StronglyMeasurable[ℱ t] (fun ω => k' ω t)
    rw [he]
    exact StronglyMeasurable.ite (ℱ.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ hG0)
      (hKa t) stronglyMeasurable_const
  · filter_upwards [hfull] with ω hω t
    simpa only [k', ite_eq_left hω] using (hprops ω hω).1 t
  · intro ω
    by_cases hω : ω ∈ G
    · simpa only [k', ite_eq_left hω] using (hprops ω hω).2
    · simp only [k', ite_eq_right hω, StieltjesFunction.measure_zero, ae_zero, Filter.eventually_bot]

section Solutions
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {l u : Ω → C(ℝ≥0, ℝ)}

/-- A genuine adapted actual Stieltjes regulator version for the lower-wall
solution, constructed under the original null-set-at-time-zero condition. -/
theorem OneLowerWallGlobalSolution.exists_adapted_pushStieltjes
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∃ k : Ω → StieltjesFunction ℝ≥0,
      (∀ ω, Continuous (k ω)) ∧ (∀ ω, k ω 0 = 0) ∧
      StronglyAdapted ℱ (fun t ω => k ω t) ∧
      (∀ᵐ ω ∂P, ∀ t, k ω t = S.push t ω) ∧
      ∀ ω, ∀ᵐ t ∂(k ω).measure, S.path t ω = l ω t := by
  have hs := S.pushStieltjes_spec
  exact exists_adapted_stieltjes_representative ℱ hnull S.push S.path (fun t ω => l ω t)
    S.push_adapted S.pushStieltjes hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

/-- The same actual adapted-regulator construction for the upper wall. The
positive increasing push is unchanged on one common full event of all times. -/
theorem OneUpperWallGlobalSolution.exists_adapted_pushStieltjes
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∃ k : Ω → StieltjesFunction ℝ≥0,
      (∀ ω, Continuous (k ω)) ∧ (∀ ω, k ω 0 = 0) ∧
      StronglyAdapted ℱ (fun t ω => k ω t) ∧
      (∀ᵐ ω ∂P, ∀ t, k ω t = S.push t ω) ∧
      ∀ ω, ∀ᵐ t ∂(k ω).measure, S.path t ω = u ω t := by
  have hs := S.pushStieltjes_spec
  exact exists_adapted_stieltjes_representative ℱ hnull S.push S.path (fun t ω => u ω t)
    S.push_adapted S.pushStieltjes hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

end Solutions

end InterlacingDiffusions.Stochastic
