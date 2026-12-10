module

/- The time-shift and locality argument follows MatrixBougerol.CanonicalItoTimeShiftDensity.
The bounded terminal bridge uses the bundled LaguerreEvolution primitives
without the full L² extension. 
-/

public import LaguerreEvolution.Internal.ItoTimeShiftBase

import Mathlib.Tactic

/-! Actual translated predictable left steps converge in the original
product-L² space to the difference of the two original horizon inputs. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace LaguerreGeneral.Internal.ItoTimeShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def translatedSteps (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (h2 : ∀ t, MemLp (K t) 2 P) (s T : ℝ≥0) (n : ℕ) :
    PredictableInterval ℱ P →₀ ℝ :=
  translateCombination ℱ s (predictableStepCombination (shiftedFiltration ℱ s) (shiftedIntegrand K s)
    (shiftedIntegrand_adapted ℱ K hKa s) (fun t => h2 (s+t)) T n)

lemma translatedSteps_coeFn (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (h2 : ∀ t, MemLp (K t) 2 P) (s T : ℝ≥0) (n : ℕ) :
    (intervalInputCombination ℱ P (translatedSteps ℱ K hKa h2 s T n) : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      fun z => predictableStepFunction (shiftedIntegrand K s) T n (z.1-(s:ℝ),z.2) := by
  apply (intervalInputCombination_coeFn ℱ P _).trans
  apply Filter.Eventually.of_forall
  intro z
  rw [translatedSteps, translateCombination_input]
  simp only [predictableStepCombination, intervalInputFunctionCombination, map_sum,
    Finsupp.linearCombination_single, one_smul, Finset.sum_apply]
  rfl

/-- Density in the original predictable L² closure, not a postulated
stochastic integral time-translation rule. -/
theorem translatedSteps_tendsto (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C : ℝ≥0) (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (s T : ℝ≥0) :
    Tendsto (fun n => intervalInputInClosure ℱ P
      (translatedSteps ℱ K hKa (boundedAdapted_memLp_two ℱ K hKa C hKb) s T n)) atTop
      (𝓝 (continuousAdaptedInput ℱ K hKa hKc C (s+T) hKb -
        continuousAdaptedInput ℱ K hKa hKc C s hKb)) := by
  let h2 := boundedAdapted_memLp_two ℱ K hKa C hKb
  let F := fun n (z : ℝ × Ω) => predictableStepFunction (shiftedIntegrand K s) T n (z.1-(s:ℝ),z.2)
  let f := fun z : ℝ × Ω => horizonIntegrand K (s+T) z - horizonIntegrand K s z
  let g := (itoTimeWindow (Ω := Ω) (s+T)).indicator (fun _ => (C : ℝ))
  have hF (n : ℕ) : MemLp (F n) 2 (volume.prod P) :=
    (Lp.memLp (intervalInputCombination ℱ P (translatedSteps ℱ K hKa h2 s T n))).ae_eq
      (translatedSteps_coeFn ℱ K hKa h2 s T n)
  have hbound (n : ℕ) : ∀ᵐ z ∂volume.prod P, ‖F n z‖ ≤ ‖g z‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hKb] with z hb
    have hstep := predictableStepFunction_bound (shiftedIntegrand K s) T C n (z.1-(s:ℝ),z.2)
      (fun t => hb (s+t))
    change ‖predictableStepFunction (shiftedIntegrand K s) T n (z.1-(s:ℝ),z.2)‖ ≤ ‖g z‖
    by_cases hz : z ∈ itoTimeWindow (s+T)
    · simp only [g, indicator_of_mem hz, Real.norm_of_nonneg C.coe_nonneg]
      by_cases hw : (z.1-(s:ℝ),z.2) ∈ itoTimeWindow T
      · simpa only [indicator_of_mem hw] using hstep
      · have hzero : ‖predictableStepFunction (shiftedIntegrand K s) T n (z.1-(s:ℝ),z.2)‖ ≤ 0 := by
          simpa only [indicator_of_notMem hw] using hstep
        exact hzero.trans C.coe_nonneg
    · have hw : (z.1-(s:ℝ),z.2) ∉ itoTimeWindow T := by
        intro h
        apply hz
        change 0 < z.1-(s:ℝ) ∧ z.1-(s:ℝ) ≤ T at h
        change 0 < z.1 ∧ z.1 ≤ (s+T : ℝ≥0)
        simp only [NNReal.coe_add]
        have hs := s.coe_nonneg
        constructor <;> linarith [h.1,h.2]
      have hf := predictableStepFunction_outside (shiftedIntegrand K s) T n (z.1-(s:ℝ),z.2) hw
      simp only [hf, g, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂volume.prod P, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hKc] with z hc
    have h := predictableStepFunction_tendsto (shiftedIntegrand K s) T (z.1-(s:ℝ),z.2)
      (hc.comp (continuous_const.add continuous_id))
    rw [← horizon_difference_shift K s T z] at h
    exact h
  obtain ⟨hf,hconv⟩ := realL2_dominated_limit F f g hF (horizonBound_memLp_two (s+T) C) hbound hpoint
  let G := continuousAdaptedInput ℱ K hKa hKc C (s+T) hKb - continuousAdaptedInput ℱ K hKa hKc C s hKb
  have hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] f :=
    (Lp.coeFn_sub _ _).trans
      ((continuousAdaptedInput_coeFn ℱ K hKa hKc C (s+T) hKb).sub
        (continuousAdaptedInput_coeFn ℱ K hKa hKc C s hKb))
  have he : hf.toLp f = G.val := Lp.ext (hf.coeFn_toLp.trans hG.symm)
  have hn (n : ℕ) : (hF n).toLp (F n) =
      (intervalInputInClosure ℱ P (translatedSteps ℱ K hKa h2 s T n)).val :=
    Lp.ext ((hF n).coeFn_toLp.trans (translatedSteps_coeFn ℱ K hKa h2 s T n).symm)
  rw [he] at hconv
  simp only [hn] at hconv
  exact tendsto_subtype_rng.mpr hconv

end LaguerreGeneral.Internal.ItoTimeShift
