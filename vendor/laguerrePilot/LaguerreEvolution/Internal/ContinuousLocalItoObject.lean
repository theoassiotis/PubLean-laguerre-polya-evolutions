module

public import LaguerreEvolution.Internal.ContinuousLocalItoIntegral
import Mathlib.Tactic

/-! A concrete continuous local integral, paired with its full actual clipped
integral characterization. No global martingale or L² assertion is made. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
variable (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
variable (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

noncomputable def continuousLocalIto : ℝ≥0 → Ω → ℝ :=
  (exists_continuous_local_ito hB ℱ hBa hind K hKa hKc).choose

lemma continuousLocalIto_spec :
    StronglyAdapted ℱ (continuousLocalIto hB ℱ hBa hind K hKa hKc) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => continuousLocalIto hB ℱ hBa hind K hKa hKc t ω)) ∧
        ∃ I : ℕ → ℝ≥0 → Ω → ℝ,
          (∀ n, StronglyAdapted ℱ (I n) ∧ Martingale (I n) ℱ P ∧
            (∀ᵐ ω ∂P, Continuous (fun t => I n t ω)) ∧ (∀ t, MemLp (I n t) 2 P) ∧
              ∀ T, ∃ H : predictableL2Closure ℱ P,
                (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                  horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
                    I n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
          ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
            ∀ t ≤ T, continuousLocalIto hB ℱ hBa hind K hKa hKc t ω = I n t ω :=
  (exists_continuous_local_ito hB ℱ hBa hind K hKa hKc).choose_spec

set_option backward.isDefEq.respectTransparency false in
lemma continuousLocalIto_prefix_bounded_agreement
    (L : ℝ≥0 → Ω → ℝ) (hLa : StronglyAdapted ℱ L)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) (C : ℝ≥0)
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ))
    (N : ℝ≥0 → Ω → ℝ) (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hNI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand L T ∧
        N T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, K s ω = L s ω) → ∀ t ≤ T,
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω = N t ω := by
  obtain ⟨_, _, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  let Kn := fun n t ω => realAmplitudeClip n (K t ω)
  have hna (n) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Filter.Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  have hloc (n : ℕ) := bounded_ito_versions_prefix_locality_continuous hB.toIsPreBrownianReal ℱ hBa hind
    (Kn n) L (hna n) hLa (hnc n) hLc n C (hnb n) hLb (I n) N
    (hIf n).2.2.1 hNc (hIf n).2.2.2.2 hNI
  filter_upwards [hchar, hKc, ae_all_iff.mpr hloc] with ω hcharω hKω hlocω
  intro T heq t ht
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hKω.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖K s ω‖ ≤ (n : ℝ) := (hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)
  apply (hcharω T n hb t ht).trans
  apply hlocω n T _ t ht
  intro s hs
  exact (realAmplitudeClip_eq_of_bound n _ (hb s hs)).trans (heq s hs)

set_option backward.isDefEq.respectTransparency false in
lemma continuousLocalIto_zero_time :
    (continuousLocalIto hB ℱ hBa hind K hKa hKc 0 : Ω → ℝ) =ᵐ[P] 0 := by
  obtain ⟨_, _, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  have hzero (n : ℕ) : I n 0 =ᵐ[P] 0 := by
    obtain ⟨H, hH, hI⟩ := (hIf n).2.2.2.2 0
    exact hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
  filter_upwards [hchar, ae_all_iff.mpr hzero] with ω hc hz
  let n : ℕ := ⌈‖K 0 ω‖⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ 0) : ‖K s ω‖ ≤ (n : ℝ) := by
    have hs0 : s = 0 := le_antisymm hs (bot_le)
    subst s
    exact Nat.le_ceil _
  exact (hc 0 n hb 0 le_rfl).trans (hz n)

end LaguerreGeneral.Internal
