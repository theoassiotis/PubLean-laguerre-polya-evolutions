module

/- The time-shift and locality argument follows MatrixBougerol.ContinuousLocalItoLocality.
The bounded terminal bridge uses the bundled LaguerreEvolution primitives
without the full L² extension. 
-/

public import LaguerreEvolution.Internal.ContinuousLocalItoObject

import Mathlib.Tactic

/-!
# Prefix locality of the actual continuous local Itô integral

Two continuous adapted integrands, with no deterministic amplitude or moment
bound, have equal actual local integrals wherever their paths agree on an
initial time interval. One almost-sure event works for every real horizon.
The proof uses the actual bounded clipped integral family and its proved
prefix locality, not an assumed locality property of a formal differential.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace LaguerreGeneral.Internal.LocalItoLocality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- Unbounded continuous adapted integrands have pathwise prefix locality on
a single full-measure event, simultaneously for every horizon. -/
theorem continuousLocalIto_prefix_locality
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, K s ω = L s ω) → ∀ t ≤ T,
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
        continuousLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  obtain ⟨_, _, J, hJf, hLchar⟩ := continuousLocalIto_spec hB ℱ hBa hind L hLa hLc
  let Ln := fun (n : ℕ) t ω => realAmplitudeClip n (L t ω)
  have hna (n : ℕ) : StronglyAdapted ℱ (Ln n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hLa t)
  have hnc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n t ω) :=
    hLc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Ln n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (L t ω)
  have hloc (n : ℕ) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    K hKa hKc (Ln n) (hna n) (hnc n) n (hnb n) (J n)
      (hJf n).2.2.1 (hJf n).2.2.2.2
  filter_upwards [hLc, hLchar, ae_all_iff.mpr hloc] with ω hLω hLcharω hlocω
  intro T heq t ht
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hLω.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖L s ω‖ ≤ (n : ℝ) :=
    (hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)
  have hprefix (s : ℝ≥0) (hs : s ≤ T) : K s ω = Ln n s ω :=
    (heq s hs).trans (realAmplitudeClip_eq_of_bound n (L s ω) (hb s hs)).symm
  exact (hlocω n T hprefix t ht).trans (hLcharω T n hb t ht).symm

/-- Indistinguishable continuous adapted integrands have indistinguishable
actual continuous local integrals. -/
theorem continuousLocalIto_indistinguishable
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hKL : ∀ᵐ ω ∂P, ∀ t, K t ω = L t ω) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
        continuousLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  filter_upwards [continuousLocalIto_prefix_locality hB ℱ hBa hind K L hKa hLa hKc hLc,
    hKL] with ω hloc heq
  intro t
  exact hloc t (fun s _ => heq s) t le_rfl

end LaguerreGeneral.Internal.LocalItoLocality
