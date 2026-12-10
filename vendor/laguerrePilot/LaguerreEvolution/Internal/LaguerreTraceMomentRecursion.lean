module

public import LaguerreEvolution.Internal.LaguerreTraceMomentRate
import Mathlib.Tactic

/-! Actual stopped moment recursion from the cutoff source SDE. Every
stopped stochastic mean and expectation/time interchange is produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_stopped_moment_recursion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ R δ W : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hW : 0 ≤ W) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (k : ℕ)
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

    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω)=S₀) (h₀W : S₀ ≤ W)
    (T t : ℝ≥0) (ht : t ≤ T) :
    let ρ := boundedClosedExitTime (fun s ω => W-laguerreTrace n (X s ω)) T
    (∫ ω,(laguerreTrace n (X (min t (ρ ω)) ω))^(k+1) ∂P) ≤ S₀^(k+1)+
      ((k+1 : ℝ)*(laguerreTraceDimension n d θ+2*k))*
        ∫ r in Ioc (0 : ℝ) (t : ℝ),∫ ω,(laguerreTrace n (X (min r.toNNReal (ρ ω)) ω))^k ∂P := by
  dsimp only
  let f := fun s ω => W-laguerreTrace n (X s ω)
  let ρ := boundedClosedExitTime f T
  let α := (k+1 : ℝ)*(laguerreTraceDimension n d θ+2*k)
  let U := fun j s ω => (laguerreTrace n (X (min s (ρ ω)) ω))^j
  have h0 : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω) ≤ W := hinit.mono fun _ hi => hi ▸ h₀W
  have hE (j : ℕ) := laguerre_trace_stopped_moment_expectation n W hW ℱ X hXa hXc hX h0 T j
  have hfa : StronglyAdapted ℱ f := fun s =>
    stronglyMeasurable_const.sub ((laguerreTrace_continuous n).comp_stronglyMeasurable (hXa s))
  have hfc : ∀ᵐ ω ∂P,Continuous (fun s => f s ω) :=
    hXc.mono fun _ hc => continuous_const.sub ((laguerreTrace_continuous n).comp hc)
  obtain ⟨I,_hI,hJm,hJc,_hJ2,hpath⟩ := laguerre_cutoff_moment_ito_martingale n d θ R δ W hR hδ hW (k+1)
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI
  let J := finiteItoDriverSum I Finset.univ
  have hJ0 : J 0=ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hpath] with ω hω
    have hh := hω 0
    simpa only [sub_self,NNReal.coe_zero,Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero] using hh.symm
  have hJs := continuous_martingale_closed_exit_prefix_mean ℱ f hfa hfc J hJm hJc T t ht
  have hJmean : (∫ ω,J (min t (ρ ω)) ω ∂P)=0 :=
    hJs.2.trans ((integral_congr_ae hJ0).trans (integral_zero Ω ℝ))
  let V := fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ),U k r.toNNReal ω
  have hVi : Integrable V P := ((hE k).2.2 t).1
  have hp : ∀ᵐ ω ∂P,U (k+1) t ω ≤ S₀^(k+1)+J (min t (ρ ω)) ω+α*V ω := by
    filter_upwards [hpath,hXc,hX,hinit] with ω hp hc hx hi
    let τ := min t (ρ ω)
    have hcap := laguerre_trace_exit_cap n W X T ω hc (hi ▸ h₀W) τ (min_le_right _ _)
    have hvτ := (traceMomentScalar_jets W (k+1) (laguerreTrace n (X τ ω)) hcap).1
    have hv0 := (traceMomentScalar_jets W (k+1) (laguerreTrace n (X 0 ω)) (hi ▸ h₀W)).1
    have he := hp τ
    change traceMomentScalar W (k+1) (laguerreTrace n (X τ ω))-
      traceMomentScalar W (k+1) (laguerreTrace n (X 0 ω))=_ at he
    rw [hvτ,hv0,hi] at he
    have hr := laguerre_trace_moment_prefix_rate_integral_le n d θ R δ W hd hθ hR hδ k
      X T t ω hc hx (hi ▸ h₀W)
    change _ ≤ α*V ω at hr
    change (laguerreTrace n (X τ ω))^(k+1) ≤ _
    linarith only [he,hr]
  have hi0 : Integrable (fun ω => S₀^(k+1)+J (min t (ρ ω)) ω) P := (integrable_const _).add hJs.1
  have hu := integral_mono_ae ((hE (k+1)).1 t) (hi0.add (hVi.const_mul α)) hp
  simp only [Pi.add_apply] at hu
  rw [integral_add hi0 (hVi.const_mul α),integral_add (integrable_const _) hJs.1,
    integral_const_mul,hJmean,integral_const,((hE k).2.2 t).2] at hu
  simp only [probReal_univ,one_smul,add_zero] at hu
  exact hu

end LaguerreGeneral.Internal
