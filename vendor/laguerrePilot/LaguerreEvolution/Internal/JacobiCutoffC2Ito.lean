module

public import LaguerreEvolution.Internal.JacobiDriftRegularization
public import LaguerreEvolution.Internal.JacobiItoCoefficients
public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import LaguerreEvolution.Internal.CompactVectorBounds
public import LaguerreEvolution.Internal.FiniteDriverItoSum
import Mathlib.Tactic

/-! Actual global C² test Itô martingales for cutoff Jacobi solutions, producing every compact derivative cap and local integrability prerequisite. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_cutoff_C2_ito_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P,∀ t,X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i,StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => I i t ω)) ∧ (∀ t,MemLp (I i t) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial f i (X t ω)*jacobiItoDiffusion (X t ω i)) S ∧
          I i S=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
      (∀ᵐ ω ∂P,Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
      (∀ t,MemLp (finiteItoDriverSum I Finset.univ t) 2 P) ∧
      ∀ᵐ ω ∂P,∀ S,f (X S ω)-f (X 0 ω)=finiteItoDriverSum I Finset.univ S ω+
        ∫ r in Ioc (0 : ℝ) (S : ℝ),
          (∑ i,vectorPartial f i (X r.toNNReal ω)*jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)+
          (1/2 : ℝ)*(∑ i,vectorSecondPartial f i i (X r.toNNReal ω)*jacobiItoDiffusion (X r.toNNReal ω i)^2) := by
  obtain ⟨C₁,C₂,hC₁,hC₂⟩ := compact_vector_derivative_bounds f hf
    (Icc (0 : Fin n → ℝ) 1) isCompact_Icc
  let A := fun t ω i => jacobiDriftRegularization n a b θ δ (X t ω) i
  let K := fun t ω i => jacobiItoDiffusion (X t ω i)
  have ha (i : Fin n) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => A r.toNNReal ω i) volume s t := by
    filter_upwards [hXc] with ω hc s t
    exact ((((jacobiDriftRegularization_lipschitz n a b θ δ hδ i).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t)
  have hKa (i : Fin n) : StronglyAdapted ℱ (fun t ω => K t ω i) := fun t =>
    jacobiItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hKc (i : Fin n) : ∀ᵐ ω ∂P,Continuous (fun t => K t ω i) :=
    hXc.mono fun _ hc => jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hKb (i : Fin n) : ∀ᵐ ω ∂P,∀ t,‖K t ω i‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    hX.mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
  have h₁ : ∀ᵐ ω ∂P,∀ t i,‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ) :=
    hX.mono fun _ hc t i => hC₁ _ (hc t) i
  have h₂ : ∀ᵐ ω ∂P,∀ t i j,‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ) :=
    hX.mono fun _ hc t i j => hC₂ _ (hc t) i j
  obtain ⟨I,hI,hF⟩ := vector_ito_C2_bounded_continuous B hB ℱ hBa hind hcross hjoint
    X A K hXa hXc ha hKa hKc (fun _ => 1) hKb hXI f hf C₁ C₂ h₁ h₂
  refine ⟨I,hI,finiteItoDriverSum_martingale ℱ I (fun i => (hI i).2.1) _,
    finiteItoDriverSum_continuous I (fun i => (hI i).2.2.1) _,
    finiteItoDriverSum_memLp_two I (fun i => (hI i).2.2.2.1) _,?_⟩
  filter_upwards [hF,hXc] with ω hω hc
  intro S
  let D := fun i (r : ℝ) => vectorPartial f i (X r.toNNReal ω)*A r.toNNReal ω i
  let Q := fun i (r : ℝ) => vectorSecondPartial f i i (X r.toNNReal ω)*K r.toNNReal ω i^2
  have hD (i : Fin n) : IntegrableOn (D i) (Ioc (0 : ℝ) (S : ℝ)) := by
    have hcD := (((vectorPartial_continuous f hf i).comp hc).mul
      ((jacobiDriftRegularization_lipschitz n a b θ δ hδ i).continuous.comp hc)).comp continuous_real_toNNReal
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (hcD.intervalIntegrable 0 S)
  have hQ (i : Fin n) : IntegrableOn (Q i) (Ioc (0 : ℝ) (S : ℝ)) := by
    have hcQ := (((vectorSecondPartial_continuous f hf i i).comp hc).mul
      ((jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)).pow 2)).comp continuous_real_toNNReal
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (hcQ.intervalIntegrable 0 S)
  have hDs : IntegrableOn (fun r => ∑ i,D i r) (Ioc (0 : ℝ) (S : ℝ)) := integrable_finsetSum _ fun i _ => hD i
  have hQs : IntegrableOn (fun r => ∑ i,Q i r) (Ioc (0 : ℝ) (S : ℝ)) := integrable_finsetSum _ fun i _ => hQ i
  have hi : (∑ i,∫ r in Ioc (0 : ℝ) (S : ℝ),D i r)+
      (1/2 : ℝ)*(∑ i,∫ r in Ioc (0 : ℝ) (S : ℝ),Q i r)=
      ∫ r in Ioc (0 : ℝ) (S : ℝ),(∑ i,D i r)+(1/2 : ℝ)*(∑ i,Q i r) := by
    rw [integral_add hDs (hQs.const_mul _),integral_const_mul,
      integral_finsetSum _ (fun i _ => hD i),integral_finsetSum _ (fun i _ => hQ i)]
  have hv := hω S
  change _ = (∑ i,I i S ω)+(∑ i,∫ r in Ioc (0 : ℝ) (S : ℝ),D i r)+
    (1/2 : ℝ)*(∑ i,∫ r in Ioc (0 : ℝ) (S : ℝ),Q i r) at hv
  simp only [finiteItoDriverSum,Finset.sum_apply]
  change _ = (∑ i,I i S ω)+∫ r in Ioc (0 : ℝ) (S : ℝ),(∑ i,D i r)+(1/2 : ℝ)*(∑ i,Q i r)
  linarith only [hv,hi]

end LaguerreGeneral.Internal
