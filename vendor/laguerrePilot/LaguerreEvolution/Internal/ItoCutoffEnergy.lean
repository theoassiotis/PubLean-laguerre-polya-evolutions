module

public import LaguerreEvolution.Internal.BoundedPicardSequence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Exact time-sliced energy for actual cutoff/terminal classes; no raw
joint-measurability or Fubini identity is assumed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma ito_terminal_cutoff_energy_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    (∫ ω, itoTerminalIsometry hB ℱ hBa hind H ω ^ 2 ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, K r.toNNReal ω ^ 2 ∂P := by
  rw [itoTerminalIsometry_energy, integral_prod _ (Lp.memLp H.val).integrable_sq]
  calc
    _ = ∫ r, (Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => ∫ ω, K r.toNNReal ω ^ 2 ∂P) r := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hH] with r hr
      rw [integral_congr_ae (hr.mono fun _ h => congrArg (fun z : ℝ => z ^ 2) h)]
      by_cases hw : r ∈ Ioc (0 : ℝ) (T : ℝ)
      · simp [horizonIntegrand, itoTimeWindow, hw]
      · simp [horizonIntegrand, itoTimeWindow, hw]
    _ = _ := integral_indicator measurableSet_Ioc

set_option backward.isDefEq.respectTransparency false in
lemma ito_terminal_difference_energy_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (H G : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T)
    (M N : Ω → ℝ)
    (hM : M =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hN : N =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G) :
    (∫ ω, (M ω - N ω) ^ 2 ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (K r.toNNReal ω - L r.toNNReal ω) ^ 2 ∂P := by
  have hsub : ((H - G).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => K t ω - L t ω) T := by
    filter_upwards [Lp.coeFn_sub H.val G.val, hH, hG] with z hz hHz hGz
    change (H.val - G.val) z = _
    rw [hz, Pi.sub_apply, hHz, hGz]
    simp only [horizonIntegrand, Set.indicator_sub]
  have hout : (fun ω => M ω - N ω) =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind (H - G) := by
    rw [map_sub]
    filter_upwards [hM, hN, Lp.coeFn_sub (itoTerminalIsometry hB ℱ hBa hind H)
      (itoTerminalIsometry hB ℱ hBa hind G)] with ω hm hn hs
    simpa only [Pi.sub_apply, hm, hn] using hs.symm
  calc
    _ = ∫ ω, itoTerminalIsometry hB ℱ hBa hind (H - G) ω ^ 2 ∂P :=
      integral_congr_ae (hout.mono fun _ h => congrArg (fun z : ℝ => z ^ 2) h)
    _ = _ := ito_terminal_cutoff_energy_time hB ℱ hBa hind _ T _ hsub

end LaguerreGeneral.Internal
