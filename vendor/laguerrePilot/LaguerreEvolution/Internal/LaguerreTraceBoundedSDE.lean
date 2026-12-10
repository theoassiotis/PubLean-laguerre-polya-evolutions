module

public import LaguerreEvolution.Internal.LaguerreTraceExit
import Mathlib.Tactic

/-! Actual bounded coordinate SDE data produce the trace exit estimate.
The only drift estimate is the pointwise sum of its literal coefficients;
the martingale, terminal classes, common-time identity and stopped means
are produced, rather than assumed expectation or probability bounds. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma nonnegative_trace_martingale_closed_exit_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (M : ℝ≥0 → Ω → ℝ) (hMm : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0=ᵐ[P] 0)
    (S₀ C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ᵐ ω ∂P, ∀ t, laguerreTrace n (X t ω) ≤ S₀+C*(t : ℝ)+M t ω)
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
  let J := fun ω => M (ρ ω) ω
  have hm := continuous_martingale_closed_exit_mean ℱ f hfa hfc M hMm hMc T
  have hJi : Integrable J P := hm.1
  have hJmean : (∫ ω,J ω ∂P)=0 := hm.2.2.trans
    ((integral_congr_ae hM0).trans (integral_zero Ω ℝ))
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
    change Z ω≤S₀+C*(ρ ω : ℝ)+J ω at he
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


set_option backward.isDefEq.respectTransparency false in
lemma bounded_coordinate_sde_trace_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X A K : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => A r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (L : Fin n → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (L i : ℝ))
    (hXI : ∀ i t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) t ∧
      (fun ω => X t ω i-X 0 ω i-∫ r in Ioc (0 : ℝ) (t : ℝ),A r.toNNReal ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (C : ℝ) (hAsum : ∀ᵐ ω ∂P, ∀ t, (∑ i,A t ω i) ≤ C) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ M 0=ᵐ[P] 0 ∧
      ∀ᵐ ω ∂P, ∀ t, laguerreTrace n (X t ω) ≤
        laguerreTrace n (X 0 ω)+C*(t : ℝ)+M t ω := by
  have hex (i : Fin n) := exists_global_bounded_ito_terminal (hB i) ℱ (hBa i) (hind i)
    (fun t ω => K t ω i) (hKa i) (hKc i) (L i) (hKb i)
  choose I hIa hIm hIc hI2 hIH using hex
  let F := fun i t ω => X t ω i-X 0 ω i-∫ r in Ioc (0 : ℝ) (t : ℝ),A r.toNNReal ω i
  have hFc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => F i t ω) := by
    filter_upwards [hXc,ha i] with ω hc haω
    exact (((continuous_apply i).comp hc).sub continuous_const).sub
      (timeIntegralPrimitive_continuous _ haω)
  have heq (i : Fin n) (t : ℝ≥0) : I i t=ᵐ[P] F i t := by
    obtain ⟨H,hH,hI⟩ := hIH i t
    obtain ⟨G,hG,hX⟩ := hXI i t
    have hHG : H=G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    rw [hHG] at hI
    exact hI.trans hX.symm
  have hpath (i : Fin n) := continuous_process_indistinguishable (I i) (F i) (hIc i) (hFc i) (heq i)
  let M := finiteItoDriverSum I Finset.univ
  have hM0 : M 0=ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr hpath] with ω hi
    simp only [M,finiteItoDriverSum,Finset.sum_apply,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    simpa only [F,sub_self,NNReal.coe_zero,Ioc_self,Measure.restrict_empty,
      integral_zero_measure,sub_zero] using hi i 0
  refine ⟨M,finiteItoDriverSum_martingale ℱ I hIm _,
    finiteItoDriverSum_continuous I hIc _,hM0,?_⟩
  filter_upwards [ae_all_iff.mpr hpath,ae_all_iff.mpr ha,hAsum] with ω hi haω hAω
  intro t
  have hdi (i : Fin n) : IntegrableOn (fun r : ℝ => A r.toNNReal ω i) (Ioc (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp (haω i 0 t)
  have hds := integrable_finsetSum Finset.univ (fun i _ => hdi i)
  have hconst : IntegrableOn (fun _r : ℝ => C) (Ioc (0 : ℝ) (t : ℝ)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hd := integral_mono_ae hds hconst (Filter.Eventually.of_forall (fun r => hAω r.toNNReal))
  rw [integral_finsetSum _ (fun i _ => hdi i),setIntegral_const,
    Real.volume_real_Ioc_of_le t.coe_nonneg,sub_zero,smul_eq_mul,mul_comm] at hd
  have he : (∑ i,I i t ω)=laguerreTrace n (X t ω)-laguerreTrace n (X 0 ω)-
      ∑ i,∫ r in Ioc (0 : ℝ) (t : ℝ),A r.toNNReal ω i := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi i t)
    simpa only [F,Finset.sum_sub_distrib,laguerreTrace] using hh
  change laguerreTrace n (X t ω) ≤ laguerreTrace n (X 0 ω)+C*(t : ℝ)+M t ω
  have hm : M t ω=∑ i,I i t ω := by simp only [M,finiteItoDriverSum,Finset.sum_apply]
  rw [hm]
  linarith only [he,hd]

set_option backward.isDefEq.respectTransparency false in
lemma bounded_nonnegative_coordinate_sde_trace_exit_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X A K : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => A r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (L : Fin n → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (L i : ℝ))
    (hXI : ∀ i t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) t ∧
      (fun ω => X t ω i-X 0 ω i-∫ r in Ioc (0 : ℝ) (t : ℝ),A r.toNNReal ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (C : ℝ) (hC : 0 ≤ C) (hAsum : ∀ᵐ ω ∂P, ∀ t, (∑ i,A t ω i) ≤ C)
    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P, laguerreTrace n (X 0 ω)=S₀)
    (R : ℝ) (hR : 0 < R) (h₀R : S₀ ≤ R) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T) ≤
      (S₀+C*(T : ℝ))/R := by
  obtain ⟨M,hm,hc,h0,htrace⟩ := bounded_coordinate_sde_trace_martingale n B hB ℱ hBa hind
    X A K hXc ha hKa hKc L hKb hXI C hAsum
  apply nonnegative_trace_martingale_closed_exit_bound n ℱ X hXa hXc hX M hm hc h0
    S₀ C hC _ hinit R hR h₀R T
  filter_upwards [htrace,hinit] with ω ht hi t
  simpa only [hi] using ht t

end LaguerreGeneral.Internal
