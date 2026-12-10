module

public import InterlacingDiffusions.Stochastic.TimeDependentReflectedTestMartingale
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import Mathlib.Tactic

/-! Actual bounded-stopping mean identities for reflected backward Neumann tests.
The continuous true martingale is constructed from the full canonical process
data, not supplied as an assumption. The argument uses the bundled LaguerreEvolution modules CountableStoppingApproximation
and ClosedExitStoppedProcessControl. The latter treats the actual raw bounded
closed-exit clock through genuine discrete stopping approximations, without
asserting that the raw clock itself is a stopping time. 
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The actual test increment at any finite bounded original-filtration stopping
time is integrable with mean zero. No integrability of the initial test value is
assumed: its increment is identified with the constructed stopped martingale. -/
theorem timeDependent_reflected_backward_neumann_bounded_stopping_mean {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial F i (timeSpaceState X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial F i j (timeSpaceState X t ω)‖ ≤ (C₂ : ℝ))
    (l r : ℝ≥0 → Ω → ι → ℝ)
    (hcL : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL i ω).measure, X t ω i = l t ω i)
    (hcU : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU i ω).measure, X t ω i = r t ω i)
    (hnL : ∀ᵐ ω ∂P, ∀ t i, X t ω i = l t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t i, X t ω i = r t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hgen : ∀ᵐ ω ∂P, ∀ t, timeSpaceGenerator F (a t ω) (K t ω) (timeSpaceState X t ω) = 0)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => F (timeSpaceState X (ρ ω) ω) - F (timeSpaceState X 0 ω)) P ∧
      (∫ ω, F (timeSpaceState X (ρ ω) ω) - F (timeSpaceState X 0 ω) ∂P) = 0 := by
  obtain ⟨M, hMa, hMm, hMc, hM2, hformula⟩ :=
    timeDependent_reflected_backward_neumann_martingale B hB ℱ hBa hind hcross hjoint
      X a K hXa hXc ha hKa hKc C hKb kL kU hkL hkU hkL0 hkU0 hRa hXI
      F hF C₁ C₂ h₁ h₂ l r hcL hcU hnL hnU hgen
  have hM0 : M 0 =ᵐ[P] (fun _ => (0 : ℝ)) := hformula.mono fun ω hω => by
    simpa only [sub_self] using (hω 0).symm
  obtain ⟨hi, _, he⟩ := continuous_martingale_bounded_stopping_mean ℱ M hMm hMc ρ hρ T hT
  have hinc : (fun ω => F (timeSpaceState X (ρ ω) ω) - F (timeSpaceState X 0 ω)) =ᵐ[P]
      (fun ω => M (ρ ω) ω) := hformula.mono fun ω hω => hω (ρ ω)
  refine ⟨hi.congr hinc.symm, ?_⟩
  calc
    _ = ∫ ω, M (ρ ω) ω ∂P := integral_congr_ae hinc
    _ = ∫ ω, M 0 ω ∂P := he
    _ = 0 := by rw [integral_congr_ae hM0, integral_zero]

/-- Actual raw closed-exit prefix increments have mean zero. The control is
strongly adapted and almost surely continuous; no stopping-time assumption on
the raw closed-exit clock, or usual conditions on the filtration, are imposed. -/
theorem timeDependent_reflected_backward_neumann_closed_exit_prefix_mean {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial F i (timeSpaceState X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial F i j (timeSpaceState X t ω)‖ ≤ (C₂ : ℝ))
    (l r : ℝ≥0 → Ω → ι → ℝ)
    (hcL : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL i ω).measure, X t ω i = l t ω i)
    (hcU : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU i ω).measure, X t ω i = r t ω i)
    (hnL : ∀ᵐ ω ∂P, ∀ t i, X t ω i = l t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t i, X t ω i = r t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hgen : ∀ᵐ ω ∂P, ∀ t, timeSpaceGenerator F (a t ω) (K t ω) (timeSpaceState X t ω) = 0)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T) :
    Integrable (fun ω => F (timeSpaceState X (min t (boundedClosedExitTime q T ω)) ω) -
      F (timeSpaceState X 0 ω)) P ∧
      (∫ ω, F (timeSpaceState X (min t (boundedClosedExitTime q T ω)) ω) -
        F (timeSpaceState X 0 ω) ∂P) = 0 := by
  obtain ⟨M, hMa, hMm, hMc, hM2, hformula⟩ :=
    timeDependent_reflected_backward_neumann_martingale B hB ℱ hBa hind hcross hjoint
      X a K hXa hXc ha hKa hKc C hKb kL kU hkL hkU hkL0 hkU0 hRa hXI
      F hF C₁ C₂ h₁ h₂ l r hcL hcU hnL hnU hgen
  have hM0 : M 0 =ᵐ[P] (fun _ => (0 : ℝ)) := hformula.mono fun ω hω => by
    simpa only [sub_self] using (hω 0).symm
  obtain ⟨hi, he⟩ := continuous_martingale_closed_exit_prefix_mean ℱ q hqa hqc M hMm hMc T t ht
  have hinc : (fun ω => F (timeSpaceState X (min t (boundedClosedExitTime q T ω)) ω) -
      F (timeSpaceState X 0 ω)) =ᵐ[P]
      (fun ω => M (min t (boundedClosedExitTime q T ω)) ω) :=
    hformula.mono fun ω hω => hω (min t (boundedClosedExitTime q T ω))
  refine ⟨hi.congr hinc.symm, ?_⟩
  calc
    _ = ∫ ω, M (min t (boundedClosedExitTime q T ω)) ω ∂P := integral_congr_ae hinc
    _ = ∫ ω, M 0 ω ∂P := he
    _ = 0 := by rw [integral_congr_ae hM0, integral_zero]

end InterlacingDiffusions.Stochastic
