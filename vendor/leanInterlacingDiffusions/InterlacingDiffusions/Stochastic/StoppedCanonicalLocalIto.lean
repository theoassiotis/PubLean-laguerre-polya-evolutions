module

public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import Mathlib.Tactic

/-! Actual stopped means for canonical continuous local Itô integrals.
Only the integrand on the supplied random prefix has a deterministic bound.
A fixed actual amplitude-clipped L² martingale supplies the stopped mean;
no global martingale or L² assertion is made for the local integral itself.
The argument uses the bundled LaguerreEvolution modules
ContinuousLocalItoObject, BoundedItoMeshApproximation,
CountableStoppingApproximation and ClosedExitStoppedProcessControl. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
/-- The full actual clipped canonical specification yields an integrable,
zero-mean value at a bounded stopping time when the original integrand has a
deterministic bound on that random prefix. -/
theorem canonicalLocalItoSpec_bounded_stopping_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (J : ℝ≥0 → Ω → ℝ)
    (hJspec : StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
        (∀ n, StronglyAdapted ℱ (G n) ∧ Martingale (G n) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => G n t ω)) ∧ (∀ t, MemLp (G n t) 2 P) ∧
            ∀ T, ∃ H : predictableL2Closure ℱ P,
              (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
                  G n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
          ∀ t ≤ T, J t ω = G n t ω)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω‖ ≤ (C : ℝ)) :
    Integrable (fun ω => J (ρ ω) ω) P ∧
      (∫ ω, J (ρ ω) ω ∂P) = 0 := by
  obtain ⟨hJa, hJc, G, hGs, hchar⟩ := hJspec
  let n : ℕ := ⌈(C : ℝ)⌉₊
  have hGn0 : G n 0 =ᵐ[P] (fun _ => (0 : ℝ)) := by
    obtain ⟨H, hH, hI⟩ := (hGs n).2.2.2.2 0
    have hz := ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH
    filter_upwards [hI, hz] with ω hIω hzω
    exact hIω.trans (by simpa only [Pi.zero_apply] using hzω)
  have heq : (fun ω => J (ρ ω) ω) =ᵐ[P] (fun ω => G n (ρ ω) ω) := by
    filter_upwards [hchar, hbound] with ω hcharω hbω
    exact hcharω (ρ ω) n (fun s hs => (hbω s hs).trans (Nat.le_ceil (C : ℝ))) (ρ ω) le_rfl
  obtain ⟨hi, _, he⟩ := continuous_martingale_bounded_stopping_mean
    ℱ (G n) (hGs n).2.1 (hGs n).2.2.1 ρ hρ T hT
  refine ⟨hi.congr heq.symm, ?_⟩
  calc
    _ = ∫ ω, G n (ρ ω) ω ∂P := integral_congr_ae heq
    _ = ∫ ω, G n 0 ω ∂P := he
    _ = 0 := by rw [integral_congr_ae hGn0, integral_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical local integral has zero bounded-stopping mean under
a deterministic bound on its integrand along the stopped prefix. -/
theorem continuousLocalIto_bounded_stopping_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω‖ ≤ (C : ℝ)) :
    Integrable (fun ω => continuousLocalIto hB ℱ hBa hind K hKa hKc (ρ ω) ω) P ∧
      (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc (ρ ω) ω ∂P) = 0 := by
  exact canonicalLocalItoSpec_bounded_stopping_mean hB ℱ hBa hind K hKa hKc
    (continuousLocalIto hB ℱ hBa hind K hKa hKc)
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc) ρ hρ T hT C hbound

set_option backward.isDefEq.respectTransparency false in
/-- The full canonical local specification yields zero mean at an actual raw
closed-exit prefix. No stopping-time assertion about the raw clock is used. -/
theorem canonicalLocalItoSpec_closed_exit_prefix_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (J : ℝ≥0 → Ω → ℝ)
    (hJspec : StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
        (∀ n, StronglyAdapted ℱ (G n) ∧ Martingale (G n) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => G n t ω)) ∧ (∀ t, MemLp (G n t) 2 P) ∧
            ∀ T, ∃ H : predictableL2Closure ℱ P,
              (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T ∧
                  G n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ᵐ ω ∂P, ∀ T (n : ℕ), (∀ s ≤ T, ‖K s ω‖ ≤ (n : ℝ)) →
          ∀ t ≤ T, J t ω = G n t ω)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T) (C : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ‖K s ω‖ ≤ (C : ℝ)) :
    Integrable (fun ω => J (min t (boundedClosedExitTime q T ω)) ω) P ∧
      (∫ ω, J (min t (boundedClosedExitTime q T ω)) ω ∂P) = 0 := by
  obtain ⟨hJa, hJc, G, hGs, hchar⟩ := hJspec
  let n : ℕ := ⌈(C : ℝ)⌉₊
  have hGn0 : G n 0 =ᵐ[P] (fun _ => (0 : ℝ)) := by
    obtain ⟨H, hH, hI⟩ := (hGs n).2.2.2.2 0
    have hz := ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH
    filter_upwards [hI, hz] with ω hIω hzω
    exact hIω.trans (by simpa only [Pi.zero_apply] using hzω)
  have heq : (fun ω => J (min t (boundedClosedExitTime q T ω)) ω) =ᵐ[P]
      (fun ω => G n (min t (boundedClosedExitTime q T ω)) ω) := by
    filter_upwards [hchar, hbound] with ω hcharω hbω
    exact hcharω (min t (boundedClosedExitTime q T ω)) n
      (fun s hs => (hbω s hs).trans (Nat.le_ceil (C : ℝ)))
      (min t (boundedClosedExitTime q T ω)) le_rfl
  obtain ⟨hi, he⟩ := continuous_martingale_closed_exit_prefix_mean
    ℱ q hqa hqc (G n) (hGs n).2.1 (hGs n).2.2.1 T t ht
  refine ⟨hi.congr heq.symm, ?_⟩
  calc
    _ = ∫ ω, G n (min t (boundedClosedExitTime q T ω)) ω ∂P := integral_congr_ae heq
    _ = ∫ ω, G n 0 ω ∂P := he
    _ = 0 := by rw [integral_congr_ae hGn0, integral_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Actual canonical-local raw closed-exit prefix mean under a deterministic
integrand bound on that prefix, using genuine clipped-martingale exit means. -/
theorem continuousLocalIto_closed_exit_prefix_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T) (C : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ‖K s ω‖ ≤ (C : ℝ)) :
    Integrable (fun ω => continuousLocalIto hB ℱ hBa hind K hKa hKc (min t (boundedClosedExitTime q T ω)) ω) P ∧
      (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc (min t (boundedClosedExitTime q T ω)) ω ∂P) = 0 := by
  exact canonicalLocalItoSpec_closed_exit_prefix_mean hB ℱ hBa hind K hKa hKc
    (continuousLocalIto hB ℱ hBa hind K hKa hKc)
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc) q hqa hqc T t ht C hbound

end InterlacingDiffusions.Stochastic
