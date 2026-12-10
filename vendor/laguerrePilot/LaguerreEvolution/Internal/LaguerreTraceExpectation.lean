module

public import LaguerreEvolution.Internal.LaguerreTraceSquareRoot
public import LaguerreEvolution.Internal.LaguerreNoiseRegularization
public import LaguerreEvolution.Internal.JacobiLimitDriftIntegrability
public import LaguerreEvolution.Internal.ContinuousLocalItoFiniteEnergy
import Mathlib.Tactic

/-! Uniform actual trace expectations and finite horizon noise energy. The
uniform estimates concern the literal source cutoffs and survive a.e. limits. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma nonnegative_trace_expectation_le_of_martingale_majorant
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (M : ℝ≥0 → Ω → ℝ) (hMm : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (S₀ C : ℝ)
    (htrace : ∀ᵐ ω ∂P, ∀ t, laguerreTrace n (X t ω) ≤ S₀+C*(t : ℝ)+M t ω)
    (T : ℝ≥0) :
    Integrable (fun ω => laguerreTrace n (X T ω)) P ∧
      (∫ ω, laguerreTrace n (X T ω) ∂P) ≤ S₀+C*(T : ℝ) := by
  have hmajor : Integrable (fun ω => S₀+C*(T : ℝ)+M T ω) P :=
    (integrable_const _).add (hMm.integrable T)
  have hTi : Integrable (fun ω => laguerreTrace n (X T ω)) P := by
    apply hmajor.mono' (((laguerreTrace_continuous n).comp_stronglyMeasurable (hXa T)).mono (ℱ.le T)).aestronglyMeasurable
    filter_upwards [htrace,hX] with ω ht hx
    rw [Real.norm_eq_abs,abs_of_nonneg (laguerreTrace_nonneg n _ (hx T))]
    exact ht T
  have hm0 : (∫ ω, M T ω ∂P) = 0 := by
    have hm := hMm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hM0).trans (integral_zero Ω ℝ))
  refine ⟨hTi,?_⟩
  have hi := integral_mono_ae hTi hmajor (htrace.mono fun _ h => h T)
  rw [integral_add (integrable_const _) (hMm.integrable T),integral_const,hm0] at hi
  simpa only [probReal_univ,one_smul,add_zero] using hi

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_sqrt_cutoff_trace_expectation_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ R δ : ℝ) (_hd : 0 ≤ d) (hθ : 0 ≤ θ) (hR : 0 ≤ R)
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
    (T : ℝ≥0) :
    Integrable (fun ω => laguerreTrace n (X T ω)) P ∧
      (∫ ω, laguerreTrace n (X T ω) ∂P) ≤ S₀+laguerreTraceDimension n d θ*(T : ℝ) := by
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
  obtain ⟨M,hm,hc,h0,htrace⟩ := bounded_coordinate_sde_trace_martingale n B hB ℱ hBa hind
    X A K hXc ha hKa hKc L hKb hXI (laguerreTraceDimension n d θ)
    (Filter.Eventually.of_forall fun ω t => laguerreDriftRegularization_sum_le n d θ R δ hθ hδ (X t ω))
  apply nonnegative_trace_expectation_le_of_martingale_majorant n ℱ X hXa hX M hm h0 S₀
    (laguerreTraceDimension n d θ) _ T
  filter_upwards [htrace,hinit] with ω ht hi t
  simpa only [hi] using ht t

lemma laguerre_sqrt_cutoff_noise_horizon_energy_bound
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
    (i : Fin n) (T : ℝ≥0) :
    Integrable (fun z => horizonIntegrand
      (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) T z ^ 2) (volume.prod P) ∧
      (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) T z ^ 2 ∂volume.prod P) ≤
        4*(T : ℝ)*(S₀+laguerreTraceDimension n d θ*(T : ℝ)) := by
  let K := fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))
  let Cσ : ℝ≥0 := ⟨2*Real.sqrt R, by positivity⟩
  have hKa : StronglyAdapted ℱ K := fun t =>
    (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    hXc.mono fun _ hc => (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp ((continuous_apply i).comp hc)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (Cσ : ℝ) :=
    Eventually.of_forall fun ω t => laguerreItoDiffusion_bound R _
      (laguerreClip_range R _ hR).1 (laguerreClip_range R _ hR).2
  have hK2 (t) := boundedAdapted_memLp_two ℱ K hKa Cσ hKb t
  have htrace (t) := laguerre_sqrt_cutoff_trace_expectation_bound n d θ R δ hd hθ hR hδ
    B hB ℱ hBa hind X hXa hXc hX hXI S₀ hinit t
  have hpoint (t : ℝ≥0) : (∫ ω, K t ω^2 ∂P) ≤ 4*(S₀+laguerreTraceDimension n d θ*(t : ℝ)) := by
    have hh := integral_mono_ae (hK2 t).integrable_sq ((htrace t).1.const_mul 4) (by
      filter_upwards [hX] with ω hx
      have hσ : K t ω^2 ≤ 4*X t ω i := by
        change laguerreItoDiffusion (laguerreClip R (X t ω i))^2 ≤ 4*X t ω i
        rw [← laguerreNoiseRegularization_zero_scale]
        exact laguerreNoiseRegularization_sq_le R 0 le_rfl _ (hx t i)
      exact hσ.trans (mul_le_mul_of_nonneg_left (laguerreTrace_coordinate_le n _ (hx t) i) (by norm_num)))
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (htrace t).2 (by norm_num))
  obtain ⟨H,hH,_hI⟩ := hXI i T
  have hF : MemLp (horizonIntegrand K T) 2 (volume.prod P) :=
    (memLp_congr_ae hH).mp (Lp.memLp H.val)
  have hEq : (∫ z, horizonIntegrand K T z^2 ∂volume.prod P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, K r.toNNReal ω^2 ∂P := by
    have he := ito_terminal_cutoff_energy_time (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) K T H hH
    rw [itoTerminalIsometry_energy] at he
    exact (integral_congr_ae (hH.mono fun _ h => congrArg (fun z : ℝ => z^2) h)).symm.trans he
  refine ⟨hF.integrable_sq,?_⟩
  rw [hEq]
  have hh := integral_mono_of_nonneg (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integrable_const (4*(S₀+laguerreTraceDimension n d θ*(T : ℝ)))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrT : (r.toNNReal : ℝ) ≤ T := NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      exact (hpoint r.toNNReal).trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hrT (laguerreTraceDimension_nonneg n d θ hd hθ))) (by norm_num)))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le T.coe_nonneg,sub_zero,smul_eq_mul] at hh
  exact hh.trans_eq (by ring)

lemma finite_horizon_noise_energy_of_ae_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (_ℱ : Filtration ℝ≥0 mΩ)
    (K : ℕ → ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ)
    (hKi : ∀ k T, Integrable (fun z => horizonIntegrand (K k) T z^2) (volume.prod P))
    (C : ℝ≥0 → ℝ) (hbound : ∀ k T, (∫ z, horizonIntegrand (K k) T z^2 ∂volume.prod P) ≤ C T)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => K k t ω) atTop (𝓝 (L t ω))) :
    ∀ T, Integrable (fun z => horizonIntegrand L T z^2) (volume.prod P) ∧
      (∫ z, horizonIntegrand L T z^2 ∂volume.prod P) ≤ C T := by
  intro T
  apply nonnegative_ae_limit_integrable_of_uniform_integral_bound (volume.prod P)
    (fun k z => horizonIntegrand (K k) T z^2) (fun z => horizonIntegrand L T z^2)
    (fun k => hKi k T) (fun k => Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => sq_nonneg _) _ (C T) (fun k => hbound k T)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hlim] with z hz
  by_cases hw : z ∈ itoTimeWindow T
  · simpa only [horizonIntegrand,indicator_of_mem hw] using (hz z.1.toNNReal).pow 2
  · simp only [horizonIntegrand,indicator_of_notMem hw]
    exact tendsto_const_nhds

end LaguerreGeneral.Internal
