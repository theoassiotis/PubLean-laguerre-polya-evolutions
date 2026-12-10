module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import LaguerreEvolution.Internal.JacobiClosedGapExit
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
public import LaguerreEvolution.Internal.FiniteDriverItoSum
import Mathlib.Tactic

/-! Source Step 2 trace stopping: actual local integrals have integrable,
zero-mean values at a closed exit when their integrands are bounded through
that exit. The trace probability estimate below produces these facts from
the actual square-root coefficients; no expectation estimate is assumed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma laguerreTrace_continuous (n : ℕ) : Continuous (laguerreTrace n) := by
  exact continuous_finsetSum _ fun i _ => continuous_apply i

set_option backward.isDefEq.respectTransparency false in
lemma continuousLocalIto_closed_exit_mean_of_prefix_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω)) (T : ℝ≥0) (N : ℕ)
    (hb : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, ‖K s ω‖ ≤ (N : ℝ)) :
    Integrable (fun ω => continuousLocalIto hB ℱ hBa hind K hKa hKc
      (boundedClosedExitTime f T ω) ω) P ∧
    (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc
      (boundedClosedExitTime f T ω) ω ∂P) = 0 := by
  obtain ⟨_,_,I,hIf,hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  have he : (fun ω => continuousLocalIto hB ℱ hBa hind K hKa hKc
      (boundedClosedExitTime f T ω) ω) =ᵐ[P]
      (fun ω => I N (boundedClosedExitTime f T ω) ω) := by
    filter_upwards [hchar,hb] with ω hc hbω
    exact hc _ N hbω _ le_rfl
  have hm := continuous_martingale_closed_exit_mean ℱ f hfa hfc (I N)
    (hIf N).2.1 (hIf N).2.2.1 T
  obtain ⟨H,hH,hI⟩ := (hIf N).2.2.2.2 0
  have h0 : I N 0 =ᵐ[P] 0 := hI.trans
    (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
  exact ⟨hm.1.congr he.symm, (integral_congr_ae he).trans
    (hm.2.2.trans ((integral_congr_ae h0).trans (integral_zero Ω ℝ)))⟩

lemma laguerreItoIntegrand_stronglyAdapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (n : ℕ)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (i : Fin n) :
    StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion (X t ω i)) := fun t =>
  laguerreItoDiffusion_continuous.comp_stronglyMeasurable
    ((continuous_apply i).comp_stronglyMeasurable (hXa t))

lemma laguerreItoIntegrand_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (n : ℕ)
    (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (i : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion (X t ω i)) :=
  hXc.mono fun _ hc => laguerreItoDiffusion_continuous.comp ((continuous_apply i).comp hc)

noncomputable def laguerreTraceNoise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (i : Fin n) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB i) ℱ (hBa i) (hind i)
    (fun t ω => laguerreItoDiffusion (X t ω i))
    (laguerreItoIntegrand_stronglyAdapted n ℱ X hXa i)
    (laguerreItoIntegrand_continuous n X hXc i)

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_trace_closed_exit_probability_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (S₀ C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ᵐ ω ∂P, ∀ t, laguerreTrace n (X t ω) = S₀+C*(t : ℝ)+
      ∑ i,laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i t ω)
    (hinit : ∀ᵐ ω ∂P, laguerreTrace n (X 0 ω)=S₀)
    (R : ℝ) (hR : 0 < R) (h₀R : S₀ ≤ R) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T) ≤
      (S₀+C*(T : ℝ))/R := by
  let f := fun t ω => R-laguerreTrace n (X t ω)
  let ρ := boundedClosedExitTime f T
  let A := closedPrefixEvent f T
  have hfa : StronglyAdapted ℱ f := fun t =>
    stronglyMeasurable_const.sub ((laguerreTrace_continuous n).comp_stronglyMeasurable (hXa t))
  have hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω) :=
    hXc.mono fun _ hc => continuous_const.sub ((laguerreTrace_continuous n).comp hc)
  have hAm : MeasurableSet A := (ℱ.le T) _ (closedPrefixEvent_measurable ℱ f hfa T)
  have hcap : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, laguerreTrace n (X s ω) ≤ R := by
    filter_upwards [hfc,hinit] with ω hc hi s hs
    have hh := boundedClosedExitTime_nonneg_through f T ω hc
      (show 0 ≤ f 0 ω by dsimp only [f]; rw [hi]; linarith) s hs
    dsimp only [f] at hh
    linarith
  let N : ℕ := ⌈2*Real.sqrt R⌉₊
  have hmean (i : Fin n) :
      Integrable (fun ω => laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i (ρ ω) ω) P ∧
      (∫ ω,laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i (ρ ω) ω ∂P)=0 := by
    apply continuousLocalIto_closed_exit_mean_of_prefix_bound (hB i) ℱ (hBa i) (hind i)
      (fun t ω => laguerreItoDiffusion (X t ω i))
      (laguerreItoIntegrand_stronglyAdapted n ℱ X hXa i)
      (laguerreItoIntegrand_continuous n X hXc i) f hfa hfc T N
    filter_upwards [hX,hcap] with ω hx hc s hs
    exact (laguerreItoDiffusion_trace_bound n R (X s ω) (hx s) (hc s hs) i).trans (Nat.le_ceil _)
  let J := fun ω => ∑ i,laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i (ρ ω) ω
  have hJi : Integrable J P := integrable_finsetSum _ fun i _ => (hmean i).1
  have hJmean : (∫ ω,J ω ∂P)=0 := by
    rw [show J=(fun ω => ∑ i,laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i (ρ ω) ω) from rfl,
      integral_finsetSum _ (fun i _ => (hmean i).1)]
    simp only [(hmean _).2,Finset.sum_const_zero]
  let Z := fun ω => laguerreTrace n (X (ρ ω) ω)
  have hZm : AEStronglyMeasurable Z P := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n X hXa hXc T T
    have he (ω) : min T (ρ ω)=ρ ω := min_eq_right (boundedClosedExitTime_le f T ω)
    change AEStronglyMeasurable (fun ω => X (min T (ρ ω)) ω) P at hm
    simp only [he] at hm
    exact (laguerreTrace_continuous n).comp_aestronglyMeasurable hm
  have hZi : Integrable Z P := by
    apply (integrable_const R).mono' hZm
    filter_upwards [hX,hcap] with ω hx hc
    rw [Real.norm_eq_abs,abs_of_nonneg (laguerreTrace_nonneg n _ (hx _))]
    exact hc _ le_rfl
  have hUpper : ∀ᵐ ω ∂P, Z ω ≤ S₀+C*(T : ℝ)+J ω := by
    filter_upwards [htrace] with ω ht
    have he := ht (ρ ω)
    have hr : (ρ ω : ℝ) ≤ T := NNReal.coe_le_coe.mpr (boundedClosedExitTime_le f T ω)
    have hh := mul_le_mul_of_nonneg_left hr hC
    change Z ω=S₀+C*(ρ ω : ℝ)+J ω at he
    linarith only [he,hh]
  have hu := integral_mono_ae hZi ((integrable_const _).add hJi) hUpper
  simp only [Pi.add_apply] at hu
  rw [integral_add (integrable_const _) hJi,hJmean] at hu
  simp only [integral_const,probReal_univ,one_smul,add_zero] at hu
  have hAi : Integrable (A.indicator (fun _ => R)) P := (integrable_const _).indicator hAm
  have hLower : ∀ᵐ ω ∂P, A.indicator (fun _ => R) ω ≤ Z ω := by
    filter_upwards [hfc,hX] with ω hc hx
    by_cases hh : ω ∈ A
    · rw [Set.indicator_of_mem hh]
      have he := boundedClosedExitTime_contact_of_closedPrefixEvent f T ω hc hh
      change R-Z ω ≤ 0 at he
      linarith
    · rw [Set.indicator_of_notMem hh]
      exact laguerreTrace_nonneg n _ (hx _)
  have hl := integral_mono_ae hAi hZi hLower
  rw [integral_indicator_const _ hAm,smul_eq_mul] at hl
  apply (le_div_iff₀ hR).mpr
  change P.real A*R ≤ S₀+C*(T : ℝ)
  exact hl.trans hu

end LaguerreGeneral.Internal
