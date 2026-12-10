module

public import LaguerreEvolution.Internal.ItoIntervalLocality
public import LaguerreEvolution.Internal.LaguerreAbsoluteDifferenceIto
import Mathlib.Tactic

/-! Interval locality for arbitrary continuous own-terminal Itô versions.
The actual terminal classes provide finite energy; no amplitude cap is required. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma own_terminal_ito_versions_interval_locality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (M N : ℝ≥0 → Ω → ℝ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hMI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand K T ∧
      M T=ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hNI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand L T ∧
      N T=ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T, r ≤ T → (∀ s, r ≤ s → s ≤ T → K s ω=L s ω) →
      ∀ t, r ≤ t → t ≤ T → M t ω-M r ω=N t ω-N r ω := by
  have hMfixed (T) : M T=ᵐ[P] continuousLocalIto hB ℱ hBa hind K hKa hKc T := by
    obtain ⟨H,hH,hM⟩ := hMI T
    exact hM.trans (continuousLocalIto_eq_own_terminal hB ℱ hBa hind K hKa hKc T H hH).symm
  have hNfixed (T) : N T=ᵐ[P] continuousLocalIto hB ℱ hBa hind L hLa hLc T := by
    obtain ⟨H,hH,hN⟩ := hNI T
    exact hN.trans (continuousLocalIto_eq_own_terminal hB ℱ hBa hind L hLa hLc T H hH).symm
  have hM := continuous_process_indistinguishable M
    (continuousLocalIto hB ℱ hBa hind K hKa hKc) hMc
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1 hMfixed
  have hN := continuous_process_indistinguishable N
    (continuousLocalIto hB ℱ hBa hind L hLa hLc) hNc
    (continuousLocalIto_spec hB ℱ hBa hind L hLa hLc).2.1 hNfixed
  filter_upwards [hM,hN,continuousLocalIto_interval_locality hB ℱ hBa hind K L hKa hLa hKc hLc r]
    with ω hm hn hi
  intro T hrT heq t hrt htT
  simpa only [← hm t,← hm r,← hn t,← hn r] using hi T hrT heq t hrt htT

end LaguerreGeneral.Internal
