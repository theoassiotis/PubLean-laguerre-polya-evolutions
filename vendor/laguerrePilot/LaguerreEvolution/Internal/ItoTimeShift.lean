module

/- The time-shift and locality argument follows MatrixBougerol.CanonicalItoTimeShift.
The bounded terminal bridge uses the bundled LaguerreEvolution primitives
without the full L² extension. 
-/

public import LaguerreEvolution.Internal.ItoTimeShiftBounded
public import LaguerreEvolution.Internal.LocalItoLocality

import Mathlib.Tactic

/-!
# Deterministic shifts of the actual continuous local Itô integral

The equality is obtained from the actual predictable integral construction.
Bounded amplitude clips are shifted first and identified with the original
integrals on pathwise compact prefixes. The final theorem requires no
amplitude, moment, or finite-horizon energy bound.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open LaguerreGeneral.Internal.LocalItoLocality

namespace LaguerreGeneral.Internal.ItoTimeShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- Actual canonical Itô integrals commute with a deterministic time shift.
The shifted Brownian motion is literally `B (s+t) - B s`; the shifted
filtration is literally `ℱ (s+t)`. One full-measure event works for every
elapsed time, without a global coefficient bound or a moment hypothesis. -/
theorem continuousLocalIto_timeShift (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc (s+t) ω -
      continuousLocalIto hB ℱ hBa hind K hKa hKc s ω =
      continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
        (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
        (shiftedIntegrand_continuous K hKc s) t ω := by
  let Kn := fun (n : ℕ) t ω => realAmplitudeClip n (K t ω)
  have hna (n : ℕ) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hnc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ hc => (realAmplitudeClip_continuous n).comp hc
  have hnb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0):ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  have hshift (n : ℕ) := bounded_continuousLocalIto_timeShift hB ℱ hBa hind
    (Kn n) (hna n) (hnc n) n (hnb n) s
  have hloc (n : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind
    K (Kn n) hKa (hna n) hKc (hnc n)
  have hsloc (n : ℕ) := continuousLocalIto_prefix_locality (shiftedBrownian_isBrownian hB s)
    (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
    (shiftedBrownian_increment_indep ℱ B hind s)
    (shiftedIntegrand K s) (shiftedIntegrand (Kn n) s)
    (shiftedIntegrand_adapted ℱ K hKa s) (shiftedIntegrand_adapted ℱ (Kn n) (hna n) s)
    (shiftedIntegrand_continuous K hKc s) (shiftedIntegrand_continuous (Kn n) (hnc n) s)
  filter_upwards [hKc, ae_all_iff.mpr hshift, ae_all_iff.mpr hloc,
    ae_all_iff.mpr hsloc] with ω hc hshiftω hlocω hslocω
  intro t
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) (s+t))).exists_bound_of_continuousOn
    hc.continuousOn
  let n : ℕ := ⌈D⌉₊
  have heq (u : ℝ≥0) (hu : u ≤ s+t) : K u ω = Kn n u ω :=
    (realAmplitudeClip_eq_of_bound n (K u ω)
      ((hD u ⟨bot_le,hu⟩).trans (Nat.le_ceil D))).symm
  have htop := hlocω n (s+t) heq (s+t) le_rfl
  have hbase := hlocω n (s+t) heq s (le_add_of_nonneg_right t.coe_nonneg)
  have hsprefix (u : ℝ≥0) (hu : u ≤ t) :
      shiftedIntegrand K s u ω = shiftedIntegrand (Kn n) s u ω := heq (s+u) (add_le_add le_rfl hu)
  have hright := hslocω n t hsprefix t le_rfl
  exact (congrArg₂ (·-·) htop hbase).trans ((hshiftω n t).trans hright.symm)

end LaguerreGeneral.Internal.ItoTimeShift
