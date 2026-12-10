module

public import LaguerreEvolution.Internal.LaguerreCollisionFamilyCompatibility
public import LaguerreEvolution.Internal.LaguerreStrictStartGluing
public import LaguerreEvolution.Internal.LaguerreTraceExpectation
public import LaguerreEvolution.Internal.LaguerreTraceExponentialMoment
public import LaguerreEvolution.Internal.LaguerreSourceL1PathControl
import Mathlib.Tactic

/-! Actual global singular source equation (1), with cutoff-independent exponential trace moments for uniformly separated ordered
nonnegative starts of fixed trace. Nonexplosion, singular drift integrability,
the canonical unbounded noise and its true martingale classes are produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_laguerre_uniformly_separated_source_sde_with_exponential_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (d θ S₀ κ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (hS₀ : 0 ≤ S₀) (hκ : 0 < κ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ξ ω i)
    (hξtrace : ∀ᵐ ω ∂P, laguerreTrace n (ξ ω) = S₀)
    (hξgap : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → κ ≤ |ξ ω i-ξ ω j|)
    (hξo : ∀ᵐ ω ∂P, StrictMono (ξ ω)) :
    ∃ Y W : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧ (Y 0 =ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, (∀ i, 0 ≤ Y t ω i) ∧ StrictMono (Y t ω)) ∧
      StronglyAdapted ℱ W ∧ (∀ᵐ ω ∂P, Continuous (fun t => W t ω)) ∧
      (∀ i, Martingale (fun t ω => W t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => W t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion (Y t ω i)) T ∧
          (fun ω => W T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, W T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, W T ω i^2 ∂P) ≤ 4*(T : ℝ)*(S₀+laguerreTraceDimension n d θ*(T : ℝ))) ∧
      (∀ i, ∃ (hKa : StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion (Y t ω i)))
        (hKc : ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion (Y t ω i))),
        (fun t ω => W t ω i) = continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => laguerreItoDiffusion (Y t ω i)) hKa hKc) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
        (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ T i, Y T ω i = ξ ω i+
        (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ (Y r.toNNReal ω) i)+W T ω i) ∧
      (∀ i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion (Y t ω i)) T ∧
        (fun ω => Y T ω i-Y 0 ω i-
          ∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ (Y r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ T, Integrable (fun ω => laguerreTrace n (Y T ω)) P ∧
        (∫ ω, laguerreTrace n (Y T ω) ∂P) ≤ S₀+laguerreTraceDimension n d θ*(T : ℝ)) ∧
      (∀ i T, Integrable (fun z => horizonIntegrand
        (fun t ω => laguerreItoDiffusion (Y t ω i)) T z^2) (volume.prod P) ∧
        (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) T z^2 ∂volume.prod P) ≤
          4*(T : ℝ)*(S₀+laguerreTraceDimension n d θ*(T : ℝ))) ∧
      ∀ (T : ℝ≥0) (ε : ℝ),0 ≤ ε → ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1 →
        Integrable (fun ω => Real.exp (ε*laguerreTrace n (Y T ω))) P ∧
        (∫ ω,Real.exp (ε*laguerreTrace n (Y T ω)) ∂P) ≤
          1/(1-ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ))) := by
  obtain ⟨X,J,hdata,_hprob,hgood⟩ := exists_laguerre_collision_cutoff_family
    n B hB ℱ hBa hind hcross hjoint d θ S₀ κ hd hθ hS₀ hκ ξ hξa hξnonneg hξtrace hξgap
  have hevent := laguerre_collision_cutoffs_eventually_identical n B hB ℱ hBa hind d θ S₀ κ
    hS₀ hκ ξ hξtrace hξgap X (fun k => (hdata k).1) (fun k => (hdata k).2.1)
    (fun k => (hdata k).2.2.2.1) (fun k => (hdata k).2.2.1)
    (fun k => (hdata k).2.2.2.2.2.2.2) hgood
  obtain ⟨Y,W,_hraw,hYa,hYc,hY0,hYo,hWa,hWc,hcan,hdrift,hrec,hlim,_hprefix⟩ :=
    laguerre_source_sde_of_eventually_identical_cutoffs n B hB ℱ hBa hind d θ S₀ κ hS₀ ξ hξo X J
      (fun k => (hdata k).1) (fun k => (hdata k).2.1) (fun k => (hdata k).2.2.2.1)
      (fun k => (hdata k).2.2.1) (fun k => (hdata k).2.2.2.2.1)
      (fun k => (hdata k).2.2.2.2.2.1) (fun k => (hdata k).2.2.2.2.2.2.1) hgood hevent
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  have hinit (k : ℕ) : ∀ᵐ ω ∂P, laguerreTrace n (X k 0 ω) = S₀ := by
    filter_upwards [(hdata k).2.2.1,hξtrace] with ω hz ht
    simpa only [hz] using ht
  have htrace (k : ℕ) (T : ℝ≥0) := laguerre_sqrt_cutoff_trace_expectation_bound n d θ
    (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) hd hθ0
    (laguerreSpatialScale_pos S₀ hS₀ k).le (half_pos (laguerreGapScale_pos S₀ κ k))
    B hB ℱ hBa hind (X k) (hdata k).1 (hdata k).2.1 (hdata k).2.2.2.1
    (hdata k).2.2.2.2.2.2.2 S₀ (hinit k) T
  have henergy (k : ℕ) (i : Fin n) (T : ℝ≥0) := laguerre_sqrt_cutoff_noise_horizon_energy_bound n d θ
    (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) hd hθ0
    (laguerreSpatialScale_pos S₀ hS₀ k).le (half_pos (laguerreGapScale_pos S₀ κ k))
    B hB ℱ hBa hind (X k) (hdata k).1 (hdata k).2.1 (hdata k).2.2.2.1
    (hdata k).2.2.2.2.2.2.2 S₀ (hinit k) i T
  have hKlim (i : Fin n) : ∀ᵐ ω ∂P, ∀ t, Tendsto
      (fun k => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) atTop
      (𝓝 (laguerreItoDiffusion (Y t ω i))) := by
    filter_upwards [hlim,hgood,ae_all_iff.mpr (fun k => (hdata k).2.2.2.1)] with ω hl hg hn t
    obtain ⟨m,htm⟩ := exists_nat_gt t
    apply ((laguerreItoDiffusion_continuous.tendsto _).comp
      (((continuous_apply i).tendsto _).comp (hl t))).congr'
    filter_upwards [hg m] with k hk
    have hcap : X k t ω i ≤ laguerreSpatialScale S₀ k := by
      exact (laguerreTrace_coordinate_le n _ (hn k t) i).trans
        ((laguerreTraceGapSensor_pos_iff n _ _ _).mp (hk t htm.le)).2.le
    rw [laguerreClip_eq_self _ _ ⟨hn k t i,hcap⟩]
    rfl
  have hYe (i : Fin n) := finite_horizon_noise_energy_of_ae_limit ℱ
    (fun k t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i)))
    (fun t ω => laguerreItoDiffusion (Y t ω i)) (fun k T => (henergy k i T).1)
    (fun T => 4*(T : ℝ)*(S₀+laguerreTraceDimension n d θ*(T : ℝ)))
    (fun k T => (henergy k i T).2) (hKlim i)
  have hYtrace (T : ℝ≥0) : Integrable (fun ω => laguerreTrace n (Y T ω)) P ∧
      (∫ ω, laguerreTrace n (Y T ω) ∂P) ≤ S₀+laguerreTraceDimension n d θ*(T : ℝ) := by
    apply nonnegative_ae_limit_integrable_of_uniform_integral_bound P
      (fun k ω => laguerreTrace n (X k T ω)) (fun ω => laguerreTrace n (Y T ω))
      (fun k => (htrace k T).1)
      (fun k => (hdata k).2.2.2.1.mono fun _ h => laguerreTrace_nonneg n _ (h T))
      (hYo.mono fun _ h => laguerreTrace_nonneg n _ (h T).1) _ _ (fun k => (htrace k T).2)
    exact hlim.mono fun _ h => ((laguerreTrace_continuous n).tendsto _).comp (h T)
  have hcoord (i : Fin n) : Martingale (fun t ω => W t ω i) ℱ P ∧
      (∀ t, MemLp (fun ω => W t ω i) 2 P) ∧
      (∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion (Y t ω i)) T ∧
        (fun ω => W T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ T, (∫ ω, W T ω i ∂P) = 0) ∧
      ∀ T, (∫ ω, W T ω i^2 ∂P) ≤ 4*(T : ℝ)*(S₀+laguerreTraceDimension n d θ*(T : ℝ)) := by
    obtain ⟨hKa,hKc,hW⟩ := hcan i
    have hWeq (T : ℝ≥0) (ω : Ω) : W T ω i =
        continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => laguerreItoDiffusion (Y t ω i)) hKa hKc T ω :=
      congrFun (congrFun hW T) ω
    simp_rw [hWeq]
    refine ⟨continuousLocalIto_martingale_of_finiteEnergy (hB i) ℱ (hBa i) (hind i)
      _ hKa hKc (fun T => (hYe i T).1),?_,?_,?_,?_⟩
    · exact fun T => continuousLocalIto_memLp_of_finiteEnergy (hB i) ℱ (hBa i) (hind i) _ hKa hKc T (hYe i T).1
    · exact continuousLocalIto_own_terminal_of_finiteEnergy (hB i) ℱ (hBa i) (hind i) _ hKa hKc (fun T => (hYe i T).1)
    · exact continuousLocalIto_zero_mean_of_finiteEnergy (hB i) ℱ (hBa i) (hind i) _ hKa hKc (fun T => (hYe i T).1)
    · intro T
      obtain ⟨H,hH,hI⟩ := continuousLocalIto_own_terminal_of_finiteEnergy
        (hB i) ℱ (hBa i) (hind i) _ hKa hKc (fun T => (hYe i T).1) T
      rw [integral_congr_ae (hI.mono fun _ h => congrArg (fun z : ℝ => z^2) h),
        itoTerminalIsometry_energy,
        integral_congr_ae (hH.mono fun _ h => congrArg (fun z : ℝ => z^2) h)]
      exact (hYe i T).2
  have hExp (T : ℝ≥0) (ε : ℝ) (hε : 0 ≤ ε)
      (hεT : ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1) :=
    laguerre_cutoff_family_limit_trace_exponential_moment n d θ hd hθ0
      (laguerreSpatialScale S₀) (fun k => laguerreGapScale S₀ κ k/2)
      (fun k => (laguerreSpatialScale_pos S₀ hS₀ k).le)
      (fun k => half_pos (laguerreGapScale_pos S₀ κ k)) B hB ℱ hBa hind hcross hjoint
      X (fun k => (hdata k).1) (fun k => (hdata k).2.1) (fun k => (hdata k).2.2.2.1)
      (fun k => (hdata k).2.2.2.2.2.2.2) S₀ hinit Y T (hlim.mono fun _ h => h T) ε hε hεT
  refine ⟨Y,W,hYa,hYc,hY0,hYo,hWa,hWc,hcoord,hcan,hdrift,hrec,?_,hYtrace,hYe,hExp⟩
  intro i T
  obtain ⟨H,hH,hWH⟩ := (hcoord i).2.2.1 T
  refine ⟨H,hH,?_⟩
  filter_upwards [hrec,hY0,hWH] with ω he h0 hw
  have hz := congrFun h0 i
  have ht := he T i
  change Y 0 ω i = ξ ω i at hz
  rw [← hw]
  linarith only [hz,ht]

set_option backward.isDefEq.respectTransparency false in
theorem laguerre_source_trace_exponential_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (d θ S₀ κ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (hS₀ : 0 ≤ S₀) (hκ : 0 < κ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ξ ω i)
    (hξtrace : ∀ᵐ ω ∂P, laguerreTrace n (ξ ω) = S₀)
    (hξgap : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → κ ≤ |ξ ω i-ξ ω j|)
    (hξo : ∀ᵐ ω ∂P, StrictMono (ξ ω))
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω)) (hX0 : X 0=ᵐ[P] ξ)
    (hXn : ∀ᵐ ω ∂P,∀ t i,0 ≤ X t ω i)
    (hXo : ∀ᵐ ω ∂P,∀ t,Monotone (X t ω))
    (hXs : ∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (X r.toNNReal ω))
    (hXd : ∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i T,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω i)) T ∧
      (fun ω => X T ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (T : ℝ),laguerreItoDrift n d θ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 ≤ ε)
    (hεT : ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1) :

    Integrable (fun ω => Real.exp (ε*laguerreTrace n (X T ω))) P ∧
      (∫ ω,Real.exp (ε*laguerreTrace n (X T ω)) ∂P) ≤
        1/(1-ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ))) := by
  obtain ⟨Y,W,hYa,hYc,hY0,hYo,_hWa,_hWc,_hWcoord,_hcan,hYd,_hrec,hYI,_hYtrace,_hYenergy,hYexp⟩ :=
    exists_laguerre_uniformly_separated_source_sde_with_exponential_moments
      n B hB ℱ hBa hind hcross hjoint d θ S₀ κ hd hθ hS₀ hκ ξ hξa hξnonneg hξtrace hξgap hξo
  have hYn : ∀ᵐ ω ∂P,∀ t i,0 ≤ Y t ω i := hYo.mono fun _ h t => (h t).1
  have hYmono : ∀ᵐ ω ∂P,∀ t,Monotone (Y t ω) := hYo.mono fun _ h t => (h t).2.monotone
  have hYs : ∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (Y r.toNNReal ω) :=
    hYo.mono fun _ h => Filter.Eventually.of_forall fun r => (h r.toNNReal).2.injective
  have h0 : X 0=ᵐ[P] Y 0 := hX0.trans hY0.symm
  have hD0eq : (fun ω => ∑ i,|X 0 ω i-Y 0 ω i|)=ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with ω hh
    simp only [hh,sub_self,abs_zero,Finset.sum_const_zero]
  have hD0 : Integrable (fun ω => ∑ i,|X 0 ω i-Y 0 ω i|) P :=
    (integrable_zero Ω ℝ P).congr hD0eq.symm
  have hc := laguerre_synchronous_l1_contraction n d θ (by linarith only [hθ]) B hB ℱ hBa hind
    X Y hXa hYa hXc hYc hXn hYn hXo hYmono hXs hYs hXd hYd hXI hYI hD0 T
  have hmean0 : (∫ ω,∑ i,|X T ω i-Y T ω i| ∂P)=0 := by
    apply le_antisymm _ (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact hc.2.trans_eq ((integral_congr_ae hD0eq).trans (integral_zero Ω ℝ))
  have heq0 := (integral_eq_zero_iff_of_nonneg
    (fun ω => Finset.sum_nonneg fun i _ => abs_nonneg (X T ω i-Y T ω i)) hc.1).mp hmean0
  have heq : X T=ᵐ[P] Y T := by
    filter_upwards [heq0] with ω hh
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (X T ω j-Y T ω j))).mp hh i (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  have he : (fun ω => Real.exp (ε*laguerreTrace n (X T ω)))=ᵐ[P]
      (fun ω => Real.exp (ε*laguerreTrace n (Y T ω))) := heq.mono fun _ h => congrArg (fun z => Real.exp (ε*laguerreTrace n z)) h
  exact ⟨(hYexp T ε hε hεT).1.congr he.symm,(integral_congr_ae he).trans_le (hYexp T ε hε hεT).2⟩

end LaguerreGeneral.Internal
