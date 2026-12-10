module

public import LaguerreEvolution.Internal.ContinuousIntegralProperties
import Mathlib.Tactic

/-! Actual uniform left-endpoint Brownian sums converge to the constructed terminal integral. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

noncomputable def uniformItoSumLp (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (h2 : ∀ t, MemLp (K t) 2 P) (T : ℝ≥0) (n : ℕ) : Ω →₂[P] ℝ :=
  (simpleItoSum_memLp_two hB ℱ (uniformItoTime T n)
    (fun i => K (uniformItoTime T n i)) (fun _ => ha _) (fun _ => h2 _)
    (fun i => hind _ _ (uniformItoTime_mono T n i.le_succ)) (n + 1)).toLp
    (simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1))

omit [IsProbabilityMeasure P] in
lemma uniformItoSumLp_coeFn (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (h2 : ∀ t, MemLp (K t) 2 P) (T : ℝ≥0) (n : ℕ) :
    (uniformItoSumLp hB ℱ hind K ha h2 T n : Ω → ℝ) =ᵐ[P]
      simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1) :=
  MemLp.coeFn_toLp _

include hBa in
lemma uniformItoSumLp_eq_terminal (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (h2 : ∀ t, MemLp (K t) 2 P) (T : ℝ≥0) (n : ℕ) :
    uniformItoSumLp hB ℱ hind K ha h2 T n = itoTerminalIsometry hB ℱ hBa hind
      (intervalInputInClosure ℱ P (predictableStepCombination ℱ K ha h2 T n)) := by
  exact (itoTerminalIsometry_on_simpleItoSum hB ℱ hBa hind (uniformItoTime T n)
    (uniformItoTime_mono T n) (fun i => K (uniformItoTime T n i))
    (fun i => ha _) (fun i => h2 _) (n + 1)).symm

include hBa in
lemma continuousAdapted_uniformItoSum_tendsto (K : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ K) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    Tendsto (fun n => uniformItoSumLp hB ℱ hind K ha
      (boundedAdapted_memLp_two ℱ K ha C hb) T n) atTop
      (nhds (itoTerminalIsometry hB ℱ hBa hind (continuousAdaptedInput ℱ K ha hc C T hb))) := by
  simp only [uniformItoSumLp_eq_terminal hB ℱ hBa hind]
  exact itoTerminalIsometry_tendsto hB ℱ hBa hind atTop _ _
    (continuousAdaptedInput_steps_tendsto ℱ K ha hc C T hb)

include hBa in
lemma continuousAdapted_uniformItoSum_mean_square_tendsto (K : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ K) (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    Tendsto (fun n => ∫ ω,
      (simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1) ω -
        itoTerminalIsometry hB ℱ hBa hind (continuousAdaptedInput ℱ K ha hc C T hb) ω) ^ 2 ∂P)
      atTop (nhds 0) := by
  let I := itoTerminalIsometry hB ℱ hBa hind (continuousAdaptedInput ℱ K ha hc C T hb)
  let S := fun n => uniformItoSumLp hB ℱ hind K ha (boundedAdapted_memLp_two ℱ K ha C hb) T n
  have hs : Tendsto S atTop (nhds I) := continuousAdapted_uniformItoSum_tendsto hB ℱ hBa hind K ha hc C T hb
  have heq (n) : (∫ ω,
      (simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1) ω - I ω) ^ 2 ∂P) =
      ‖S n - I‖ ^ 2 := by
    rw [realL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (S n) I,
      uniformItoSumLp_coeFn hB ℱ hind K ha (boundedAdapted_memLp_two ℱ K ha C hb) T n] with ω hsub hS
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hS]
  change Tendsto (fun n => ∫ ω,
    (simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1) ω - I ω) ^ 2 ∂P)
    atTop (nhds 0)
  simp only [heq]
  simpa only [zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_iff_norm_sub_tendsto_zero.mp hs).pow 2

end LaguerreGeneral.Internal
