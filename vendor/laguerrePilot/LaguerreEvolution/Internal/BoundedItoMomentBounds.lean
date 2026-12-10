module

public import LaguerreEvolution.Internal.ContinuousScalarItoFormula
import Mathlib.Tactic

/-! Actual zero means and energy caps from full cutoff/terminal characterizations. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

lemma ito_terminal_characterization_zero_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K I : ℝ≥0 → Ω → ℝ) (hm : Martingale I ℱ P)
    (hI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
        I T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H) :
    ∀ T, (∫ ω, I T ω ∂P) = 0 := by
  intro T
  obtain ⟨H, hH, hIH⟩ := hI 0
  have hz := hIH.trans (ito_terminal_cutoff_zero hB ℱ hBa hind K H hH)
  have he := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ] at he
  exact he.symm.trans ((integral_congr_ae hz).trans (integral_zero Ω ℝ))

lemma ito_terminal_characterization_energy_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K I : ℝ≥0 → Ω → ℝ) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
        I T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H) :
    ∀ T, (∫ ω, I T ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 * T := by
  intro T
  obtain ⟨H, hH, hIH⟩ := hI T
  calc
    _ = ∫ ω, itoTerminalIsometry hB ℱ hBa hind H ω ^ 2 ∂P := integral_congr_ae
      (hIH.mono fun _ h => congrArg (fun z : ℝ => z ^ 2) h)
    _ ≤ _ := bounded_cutoff_terminal_energy_le hB ℱ hBa hind K C T hb H hH

end LaguerreGeneral.Internal
