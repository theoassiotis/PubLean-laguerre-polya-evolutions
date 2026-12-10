module

public import LaguerreEvolution.Internal.ContinuousScalarItoFormula
import Mathlib.Tactic

/-! Subtraction of actual cutoff/terminal representations for the SAME driver. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma scalar_ito_representation_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X Y a b K L : ℝ≥0 → Ω → ℝ)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H)
    (hYI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H) :
    ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω - L t ω) S ∧
        (fun ω => (X S ω - Y S ω) - (X 0 ω - Y 0 ω) -
          ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω - b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H := by
  intro S
  obtain ⟨H, hH, hX⟩ := hXI S
  obtain ⟨G, hG, hY⟩ := hYI S
  refine ⟨H - G, ?_, ?_⟩
  · have hsub := Lp.coeFn_sub H.val G.val
    filter_upwards [hsub, hH, hG] with z hz hHz hGz
    change (H.val - G.val) z = _
    rw [hz, Pi.sub_apply, hHz, hGz]
    simp only [horizonIntegrand, Set.indicator_sub]
  · have hsub := Lp.coeFn_sub (itoTerminalIsometry hB ℱ hBa hind H)
      (itoTerminalIsometry hB ℱ hBa hind G)
    have hmap : itoTerminalIsometry hB ℱ hBa hind (H - G) =
        itoTerminalIsometry hB ℱ hBa hind H - itoTerminalIsometry hB ℱ hBa hind G := map_sub _ _ _
    rw [hmap]
    filter_upwards [hsub, hX, hY, ha, hb] with ω hs hXω hYω haω hbω
    have hai : IntegrableOn (fun r : ℝ => a r.toNNReal ω) (Ioc (0 : ℝ) (S : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (haω 0 S)
    have hbi : IntegrableOn (fun r : ℝ => b r.toNNReal ω) (Ioc (0 : ℝ) (S : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (hbω 0 S)
    rw [hs, Pi.sub_apply, integral_sub hai hbi]
    linarith only [hXω, hYω]

end LaguerreGeneral.Internal
