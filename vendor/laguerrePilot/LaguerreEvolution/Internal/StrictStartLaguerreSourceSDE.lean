module

public import LaguerreEvolution.Internal.LaguerreCollisionFamilyCompatibility
public import LaguerreEvolution.Internal.LaguerreStrictStartGluing
public import LaguerreEvolution.Internal.LaguerreTraceExpectation
import Mathlib.Tactic

/-! Actual global singular source equation (1) for uniformly separated ordered
nonnegative starts of fixed trace. Nonexplosion, singular drift integrability,
the canonical unbounded noise and its true martingale classes are produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_laguerre_uniformly_separated_source_sde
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
      ∀ i T, Integrable (fun z => horizonIntegrand
        (fun t ω => laguerreItoDiffusion (Y t ω i)) T z^2) (volume.prod P) ∧
        (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) T z^2 ∂volume.prod P) ≤
          4*(T : ℝ)*(S₀+laguerreTraceDimension n d θ*(T : ℝ)) := by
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
  refine ⟨Y,W,hYa,hYc,hY0,hYo,hWa,hWc,hcoord,hcan,hdrift,hrec,?_,hYtrace,hYe⟩
  intro i T
  obtain ⟨H,hH,hWH⟩ := (hcoord i).2.2.1 T
  refine ⟨H,hH,?_⟩
  filter_upwards [hrec,hY0,hWH] with ω he h0 hw
  have hz := congrFun h0 i
  have ht := he T i
  change Y 0 ω i = ξ ω i at hz
  rw [← hw]
  linarith only [hz,ht]

end LaguerreGeneral.Internal
