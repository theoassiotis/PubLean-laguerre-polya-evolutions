module

public import LaguerreEvolution.Internal.LaguerreTraceBoundedSDE
public import LaguerreEvolution.Internal.LaguerreDriftRegularity
public import LaguerreEvolution.Internal.LaguerreTraceStoppedLogBarrier
import Mathlib.Tactic

/-! The trace estimate for the actual regularized Laguerre SDE, uniformly
in its spatial, gap and noise regularization scales. All stochastic terms
are the solution's own original-driver terminal classes. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_sqrt_cutoff_trace_exit_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ R δ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hR : 0 ≤ R)
    (hδ : 0 < δ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hXI : ∀ i t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) t ∧
      (fun ω => X t ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (t : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P, laguerreTrace n (X 0 ω)=S₀)
    (W : ℝ) (hW : 0 < W) (h₀W : S₀ ≤ W) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => W-laguerreTrace n (X t ω)) T) ≤
      (S₀+laguerreTraceDimension n d θ*(T : ℝ))/W := by
  let A := fun t ω i => laguerreDriftRegularization n d θ R δ (X t ω) i
  let K := fun t ω i => laguerreItoDiffusion (laguerreClip R (X t ω i))
  have ha (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => A r.toNNReal ω i) volume s t := by
    filter_upwards [hXc] with ω hc s t
    exact ((((continuous_apply i).comp
      (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous).comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hKa (i : Fin n) : StronglyAdapted ℱ (fun t ω => K t ω i) := fun t =>
    (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hKc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    hXc.mono fun _ hc => (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp ((continuous_apply i).comp hc)
  let L : Fin n → ℝ≥0 := fun _ => Real.toNNReal (2*Real.sqrt R)
  have hL : ∀ i, (L i : ℝ)=2*Real.sqrt R := fun _ => Real.coe_toNNReal _ (by positivity)
  have hKb (i : Fin n) : ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (L i : ℝ) := by
    rw [hL i]
    exact Filter.Eventually.of_forall fun ω t => laguerreItoDiffusion_bound R _ (laguerreClip_range R _ hR).1 (laguerreClip_range R _ hR).2
  apply bounded_nonnegative_coordinate_sde_trace_exit_bound n B hB ℱ hBa hind
    X A K hXa hXc hX ha hKa hKc L hKb hXI (laguerreTraceDimension n d θ)
    (laguerreTraceDimension_nonneg n d θ hd hθ) _ S₀ hinit W hW h₀W T
  exact Filter.Eventually.of_forall fun ω t => laguerreDriftRegularization_sum_le n d θ R δ hθ hδ (X t ω)

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_gap_probability_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ R δ ℓ η κ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η)
    (hηR : η < R) (hηκ : η ≤ κ)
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
    (hgap0 : ∀ᵐ ω ∂P,∀ i j,i ≠ j → κ ≤ |X 0 ω i-X 0 ω j|)
    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω)=S₀) (h₀R : S₀ ≤ R) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T) ≤
      ((1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*(Real.log R-Real.log κ))/(Real.log R-Real.log η)+
        (S₀+laguerreTraceDimension n d θ*(T : ℝ))/R := by
  have hη : 0 < η := hδ.trans_le hδη
  have hR : 0 < R := hη.trans hηR
  have ht0 : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω) ≤ R := hinit.mono fun _ hi => hi ▸ h₀R
  have hb := laguerre_cutoff_stopped_log_barrier n d θ R δ ℓ η κ hθ hδ hℓ hδη hℓη hηR hηκ
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI hgap0 ht0 T
  have htr := laguerre_sqrt_cutoff_trace_exit_bound n d θ R δ hd (by linarith only [hθ])
    hR.le hδ B hB ℱ hBa hind X hXa hXc hX hXI S₀ hinit R hR h₀R T
  let A := closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T
  let D := closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T
  have hs : A ⊆ (A \ D) ∪ D := by
    intro ω hω
    by_cases hh : ω ∈ D
    · exact Or.inr hh
    · exact Or.inl ⟨hω,hh⟩
  exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans (add_le_add hb htr)

end LaguerreGeneral.Internal
