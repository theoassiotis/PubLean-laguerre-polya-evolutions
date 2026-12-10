module

public import LaguerreEvolution.Internal.LaguerreTraceMomentEnvelope
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Removal of trace stopping by the actual continuous sample paths and
Fatou's lemma. The factorial moment estimate is independent of the cap. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma nonnegative_ae_limit_integral_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (G : ℕ → Ω → ℝ) (f : Ω → ℝ) (hGi : ∀ j,Integrable (G j) P)
    (hGn : ∀ j,∀ᵐ ω ∂P,0 ≤ G j ω) (hfn : ∀ᵐ ω ∂P,0 ≤ f ω)
    (hlim : ∀ᵐ ω ∂P,Tendsto (fun j => G j ω) atTop (𝓝 (f ω)))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ j,(∫ ω,G j ω ∂P) ≤ M) :
    Integrable f P ∧ (∫ ω,f ω ∂P) ≤ M := by
  have hfm : AEStronglyMeasurable f P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hGi j).aestronglyMeasurable) hlim
  have hlim' : ∀ᵐ ω ∂P,Tendsto (fun j => ENNReal.ofReal (G j ω)) atTop (𝓝 (ENNReal.ofReal (f ω))) :=
    hlim.mono fun _ h => ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have hfatou : (∫⁻ ω,ENNReal.ofReal (f ω) ∂P) ≤
      liminf (fun j => ∫⁻ ω,ENNReal.ofReal (G j ω) ∂P) atTop := by
    calc
      _ = ∫⁻ ω,liminf (fun j => ENNReal.ofReal (G j ω)) atTop ∂P :=
        lintegral_congr_ae (hlim'.mono fun _ h => h.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' fun j => (hGi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hB (j) : (∫⁻ ω,ENNReal.ofReal (G j ω) ∂P) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi j) (hGn j)]
    exact ENNReal.ofReal_le_ofReal (hbound j)
  have hF : (∫⁻ ω,ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal M :=
    hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hB).frequently)
  have hfi : Integrable f P := ⟨hfm,(hasFiniteIntegral_iff_ofReal hfn).mpr
    (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfn] at hF
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hF

lemma boundedClosedExitTime_eq_cap_of_positive {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => f s ω)) (hp : ∀ s ≤ T,0 < f s ω) :
    boundedClosedExitTime f T ω=T := by
  apply le_antisymm (boundedClosedExitTime_le f T ω)
  by_contra! hh
  exact (not_le_of_gt (hp _ (boundedClosedExitTime_le f T ω))) (boundedClosedExitTime_touch f T ω hc hh)

lemma stopped_trace_powers_tendsto {Ω : Type*} (n : ℕ) (S₀ : ℝ) (hS₀ : 0 ≤ S₀)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (k : ℕ) :
    Tendsto (fun j : ℕ => (laguerreTrace n
      (X (min T (boundedClosedExitTime (fun s ω => (S₀+1+j)-laguerreTrace n (X s ω)) T ω)) ω))^k)
      atTop (𝓝 ((laguerreTrace n (X T ω))^k)) := by
  have htc : Continuous (fun s => laguerreTrace n (X s ω)) := (laguerreTrace_continuous n).comp hc
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn htc.continuousOn
  have he : (fun j : ℕ => (laguerreTrace n
      (X (min T (boundedClosedExitTime (fun s ω => (S₀+1+j)-laguerreTrace n (X s ω)) T ω)) ω))^k)=ᶠ[atTop]
      (fun _ => (laguerreTrace n (X T ω))^k) := by
    filter_upwards [eventually_ge_atTop (⌈C⌉₊ : ℕ)] with j hj
    have hCj : C ≤ (j : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hj)
    have hexit := boundedClosedExitTime_eq_cap_of_positive
      (fun s ω => (S₀+1+j)-laguerreTrace n (X s ω)) T ω (continuous_const.sub htc) (by
        intro s hs
        have hh := (le_abs_self (laguerreTrace n (X s ω))).trans
          (by simpa only [Real.norm_eq_abs] using hC s ⟨bot_le,hs⟩)
        linarith only [hh,hCj,hS₀])
    rw [hexit,min_self]
  exact tendsto_const_nhds.congr' he.symm

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_trace_moment_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (k : ℕ)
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

    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω)=S₀)
    (T : ℝ≥0) :
    Integrable (fun ω => (laguerreTrace n (X T ω))^k) P ∧
    (∫ ω,(laguerreTrace n (X T ω))^k ∂P) ≤
      (k.factorial : ℝ)*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ))^k := by
  have hS₀ : 0 ≤ S₀ := by
    obtain ⟨ω,hx,hi⟩ := (hX.and hinit).exists
    rw [← hi]
    exact laguerreTrace_nonneg n _ (hx 0)
  let W := fun j : ℕ => S₀+1+j
  have hW (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity
  have h₀W (j : ℕ) : S₀ ≤ W j := by dsimp only [W]; have hh := Nat.cast_nonneg (α := ℝ) j; linarith only [hh]
  let G := fun (j : ℕ) ω => (laguerreTrace n
    (X (min T (boundedClosedExitTime (fun s ω => W j-laguerreTrace n (X s ω)) T ω)) ω))^k
  have hGi (j : ℕ) : Integrable (G j) P :=
    (laguerre_trace_stopped_moment_expectation n (W j) (hW j) ℱ X hXa hXc hX
      (hinit.mono fun _ hi => hi ▸ h₀W j) T k).1 T
  have hGn (j : ℕ) : ∀ᵐ ω ∂P,0 ≤ G j ω :=
    hX.mono fun _ hx => pow_nonneg (laguerreTrace_nonneg n _ (hx _)) _
  have hfn : ∀ᵐ ω ∂P,0 ≤ (laguerreTrace n (X T ω))^k :=
    hX.mono fun _ hx => pow_nonneg (laguerreTrace_nonneg n _ (hx T)) _
  have hlim : ∀ᵐ ω ∂P,Tendsto (fun j => G j ω) atTop (𝓝 ((laguerreTrace n (X T ω))^k)) :=
    hXc.mono fun ω hc => stopped_trace_powers_tendsto n S₀ hS₀ X T ω hc k
  apply nonnegative_ae_limit_integral_bound G _ hGi hGn hfn hlim
    ((k.factorial : ℝ)*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ))^k) (by
      have hC := laguerreTraceDimension_nonneg n d θ hd hθ
      positivity)
  intro j
  exact laguerre_cutoff_stopped_moment_factorial_bound n d θ R δ (W j) hR hδ (hW j) hd hθ k
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI S₀ hinit (h₀W j) T T le_rfl

end LaguerreGeneral.Internal
