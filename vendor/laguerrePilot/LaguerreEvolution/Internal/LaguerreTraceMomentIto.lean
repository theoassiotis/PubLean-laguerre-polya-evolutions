module

public import LaguerreEvolution.Internal.LaguerreDriftRegularity
public import LaguerreEvolution.Internal.LaguerreTraceMomentTest
public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import LaguerreEvolution.Internal.CompactVectorBounds
public import LaguerreEvolution.Internal.FiniteDriverItoSum
import Mathlib.Tactic

/-! Actual smooth trace-moment Itô formula for spatial/gap cutoff Laguerre solutions, with global derivative caps and full original-driver terminal classes produced internally. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_moment_ito_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ R δ W : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hW : 0 ≤ W) (k : ℕ)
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
    (hX : ∀ᵐ ω ∂P,∀ t i,0 ≤ X t ω i)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    :
    ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i,StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => I i t ω)) ∧ (∀ t,MemLp (I i t) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial (traceMomentTest n W k) i (X t ω)*laguerreItoDiffusion (laguerreClip R (X t ω i))) S ∧
          I i S=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
      (∀ᵐ ω ∂P,Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
      (∀ t,MemLp (finiteItoDriverSum I Finset.univ t) 2 P) ∧
      ∀ᵐ ω ∂P,∀ S,traceMomentTest n W k (X S ω)-traceMomentTest n W k (X 0 ω)=finiteItoDriverSum I Finset.univ S ω+
        ∫ r in Ioc (0 : ℝ) (S : ℝ),
          (∑ i,vectorPartial (traceMomentTest n W k) i (X r.toNNReal ω)*laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)+
          (1/2 : ℝ)*(∑ i,vectorSecondPartial (traceMomentTest n W k) i i (X r.toNNReal ω)*laguerreItoDiffusion (laguerreClip R (X r.toNNReal ω i))^2) := by
  let f := traceMomentTest n W k
  have hf := traceMomentTest_contDiff n W k
  obtain ⟨C₁,C₂,hC₁,hC₂⟩ := traceMomentScalar_global_nonneg_derivative_bounds W hW k
  let A := fun t ω i => laguerreDriftRegularization n d θ R δ (X t ω) i
  let K := fun t ω i => laguerreItoDiffusion (laguerreClip R (X t ω i))
  have hAc (i : Fin n) : Continuous (fun z => laguerreDriftRegularization n d θ R δ z i) :=
    (continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous
  have ha (i : Fin n) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => A r.toNNReal ω i) volume s t := by
    filter_upwards [hXc] with ω hc s t
    exact (((hAc i).comp hc).comp continuous_real_toNNReal).intervalIntegrable s t
  have hKa (i : Fin n) : StronglyAdapted ℱ (fun t ω => K t ω i) := fun t =>
    (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hKc (i : Fin n) : ∀ᵐ ω ∂P,Continuous (fun t => K t ω i) :=
    hXc.mono fun _ hc => (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp ((continuous_apply i).comp hc)
  let Cσ : ℝ≥0 := Real.toNNReal (2*Real.sqrt R)
  have hCσ : (Cσ : ℝ)=2*Real.sqrt R := Real.coe_toNNReal _ (by positivity)
  have hKb (i : Fin n) : ∀ᵐ ω ∂P,∀ t,‖K t ω i‖ ≤ (Cσ : ℝ) := by
    rw [hCσ]
    exact Filter.Eventually.of_forall fun ω t => laguerreItoDiffusion_bound R _
      (laguerreClip_range R _ hR).1 (laguerreClip_range R _ hR).2
  have h₁ : ∀ᵐ ω ∂P,∀ t i,‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ) :=
    hX.mono fun ω hx t i => by
      rw [(traceMomentTest_vector_jets n W k (X t ω) i i).1]
      exact hC₁ _ (laguerreTrace_nonneg n _ (hx t))
  have h₂ : ∀ᵐ ω ∂P,∀ t i j,‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ) :=
    hX.mono fun ω hx t i j => by
      rw [(traceMomentTest_vector_jets n W k (X t ω) i j).2]
      exact hC₂ _ (laguerreTrace_nonneg n _ (hx t))
  obtain ⟨I,hI,hF⟩ := vector_ito_C2_bounded_continuous B hB ℱ hBa hind hcross hjoint
    X A K hXa hXc ha hKa hKc (fun _ => Cσ) hKb hXI f hf C₁ C₂ h₁ h₂
  refine ⟨I,hI,finiteItoDriverSum_martingale ℱ I (fun i => (hI i).2.1) _,
    finiteItoDriverSum_continuous I (fun i => (hI i).2.2.1) _,
    finiteItoDriverSum_memLp_two I (fun i => (hI i).2.2.2.1) _,?_⟩
  filter_upwards [hF,hXc] with ω hω hc
  intro S
  let D := fun i (r : ℝ) => vectorPartial f i (X r.toNNReal ω)*A r.toNNReal ω i
  let Q := fun i (r : ℝ) => vectorSecondPartial f i i (X r.toNNReal ω)*K r.toNNReal ω i^2
  have hD (i : Fin n) : IntegrableOn (D i) (Ioc (0 : ℝ) (S : ℝ)) := by
    have hcD := (((vectorPartial_continuous f hf i).comp hc).mul
      ((hAc i).comp hc)).comp continuous_real_toNNReal
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (hcD.intervalIntegrable 0 S)
  have hQ (i : Fin n) : IntegrableOn (Q i) (Ioc (0 : ℝ) (S : ℝ)) := by
    have hcQ := (((vectorSecondPartial_continuous f hf i i).comp hc).mul
      (((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp ((continuous_apply i).comp hc)).pow 2)).comp continuous_real_toNNReal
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
