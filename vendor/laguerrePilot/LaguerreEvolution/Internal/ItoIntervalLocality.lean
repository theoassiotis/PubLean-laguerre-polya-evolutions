module

public import LaguerreEvolution.Internal.ItoTimeShift
import Mathlib.Tactic

/-! Actual increment locality on a deterministic interval, derived from the
ported time-shift proof and unbounded prefix locality. The full-measure event
may depend on the fixed left endpoint; it covers every right endpoint. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal.ItoTimeShift LaguerreGeneral.Internal.LocalItoLocality

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

theorem continuousLocalIto_interval_locality
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T, r ≤ T → (∀ s, r ≤ s → s ≤ T → K s ω=L s ω) →
      ∀ t, r ≤ t → t ≤ T →
        continuousLocalIto hB ℱ hBa hind K hKa hKc t ω-
          continuousLocalIto hB ℱ hBa hind K hKa hKc r ω=
        continuousLocalIto hB ℱ hBa hind L hLa hLc t ω-
          continuousLocalIto hB ℱ hBa hind L hLa hLc r ω := by
  have hsK := continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc r
  have hsL := continuousLocalIto_timeShift hB ℱ hBa hind L hLa hLc r
  have hloc := continuousLocalIto_prefix_locality (shiftedBrownian_isBrownian hB r)
    (shiftedFiltration ℱ r) (shiftedBrownian_adapted ℱ B hBa r)
    (shiftedBrownian_increment_indep ℱ B hind r)
    (shiftedIntegrand K r) (shiftedIntegrand L r)
    (shiftedIntegrand_adapted ℱ K hKa r) (shiftedIntegrand_adapted ℱ L hLa r)
    (shiftedIntegrand_continuous K hKc r) (shiftedIntegrand_continuous L hLc r)
  filter_upwards [hsK,hsL,hloc] with ω hK hL hl
  intro T hrT heq t hrt htT
  have hp (u : ℝ≥0) (hu : u ≤ T-r) : shiftedIntegrand K r u ω=shiftedIntegrand L r u ω := by
    apply heq (r+u) (le_add_of_nonneg_right u.coe_nonneg)
    calc
      r+u ≤ r+(T-r) := add_le_add le_rfl hu
      _ = T := add_tsub_cancel_of_le hrT
  have he := hl (T-r) hp (t-r) (tsub_le_tsub_right htT r)
  have hkr := hK (t-r)
  have hlr := hL (t-r)
  rw [add_tsub_cancel_of_le hrt] at hkr hlr
  exact hkr.trans (he.trans hlr.symm)

theorem bounded_ito_versions_interval_locality
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) (C D : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (D : ℝ))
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
  have hK := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    K hKa hKc K hKa hKc C hKb M hMc hMI
  have hL := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    L hLa hLc L hLa hLc D hLb N hNc hNI
  filter_upwards [continuousLocalIto_interval_locality hB ℱ hBa hind K L hKa hLa hKc hLc r,
    hK,hL] with ω hi hk hl
  intro T hrT heq t hrt htT
  have he := hi T hrT heq t hrt htT
  rw [hk T (fun _ _ => rfl) t htT,hk T (fun _ _ => rfl) r hrT,
    hl T (fun _ _ => rfl) t htT,hl T (fun _ _ => rfl) r hrT] at he
  exact he

end LaguerreGeneral.Internal
