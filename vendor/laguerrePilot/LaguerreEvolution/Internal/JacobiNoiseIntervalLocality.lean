module

public import LaguerreEvolution.Internal.ItoIntervalLocality
public import LaguerreEvolution.Internal.JacobiItoCoefficients
import Mathlib.Tactic

/-! Downstream use for actual Jacobi square-root noise integral versions.
State equality is required only on [r,T]; no equality before r is assumed.
This supplies integral locality, not the existence of a singular solution. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

theorem jacobi_noise_integral_interval_locality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X Y M N : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hMI : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) T ∧
      (fun ω => M T ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hNI : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) T ∧
      (fun ω => N T ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (r : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T, r ≤ T → (∀ s, r ≤ s → s ≤ T → X s ω=Y s ω) →
      ∀ t, r ≤ t → t ≤ T → M t ω-M r ω=N t ω-N r ω := by
  let K := fun i t ω => jacobiItoDiffusion (X t ω i)
  let L := fun i t ω => jacobiItoDiffusion (Y t ω i)
  have hKa (i : Fin n) : StronglyAdapted ℱ (K i) := fun t =>
    jacobiItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hLa (i : Fin n) : StronglyAdapted ℱ (L i) := fun t =>
    jacobiItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hKc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    hXc.mono fun _ hc => jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hLc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) :=
    hYc.mono fun _ hc => jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hKb (i : Fin n) : ∀ᵐ ω ∂P, ∀ t, ‖K i t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    hX.mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
  have hLb (i : Fin n) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    hY.mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
  have hloc (i : Fin n) := bounded_ito_versions_interval_locality (hB i) ℱ (hBa i) (hind i)
    (K i) (L i) (hKa i) (hLa i) (hKc i) (hLc i) 1 1 (hKb i) (hLb i)
    (fun t ω => M t ω i) (fun t ω => N t ω i)
    (hMc.mono fun _ hc => (continuous_apply i).comp hc)
    (hNc.mono fun _ hc => (continuous_apply i).comp hc) (hMI i) (hNI i) r
  filter_upwards [ae_all_iff.mpr hloc] with ω hh
  intro T hrT heq t hrt htT
  funext i
  apply hh i T hrT _ t hrt htT
  intro s hrs hsT
  change jacobiItoDiffusion (X s ω i)=jacobiItoDiffusion (Y s ω i)
  rw [heq s hrs hsT]

end LaguerreGeneral.Internal
