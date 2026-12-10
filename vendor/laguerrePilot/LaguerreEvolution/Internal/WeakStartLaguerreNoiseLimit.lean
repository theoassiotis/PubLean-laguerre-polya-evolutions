module

public import LaguerreEvolution.Internal.WeakStartLaguerrePathLimit
public import LaguerreEvolution.Internal.LaguerreSourceWeakLimitL1
public import LaguerreEvolution.Internal.LaguerreWeakLimitNoise
import Mathlib.Tactic

/-! Original-data weak Laguerre paths and their actual original-driver canonical
noise, with all L1 and mean-square convergence rates produced internally. The
singular source equation at the weak limit remains a subsequent obligation. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_laguerre_path_noise_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : Fin n → ℝ) (hxo : Monotone x) (hxn : ∀ i, 0 ≤ x i) :
    ∃ (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y J : ℝ≥0 → Ω → Fin n → ℝ),
      (∀ k : ℕ,
      StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (X k) t ω)) ∧ ((X k) 0 =ᵐ[P] (fun _ω : Ω => laguerreStrictInitialState n x k)) ∧
      (∀ᵐ ω ∂P, ∀ t, (∀ i, 0 ≤ (X k) t ω i) ∧ StrictMono ((X k) t ω)) ∧
      StronglyAdapted ℱ (W k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (W k) t ω)) ∧
      (∀ i, Martingale (fun t ω => (W k) t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => (W k) t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T ∧
          (fun ω => (W k) T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, (W k) T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, (W k) T ω i^2 ∂P) ≤ 4*(T : ℝ)*((laguerreTrace n (laguerreStrictInitialState n x k))+laguerreTraceDimension n d θ*(T : ℝ))) ∧
      (∀ i, ∃ (hKa : StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion ((X k) t ω i)))
        (hKc : ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion ((X k) t ω i))),
        (fun t ω => (W k) t ω i) = continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => laguerreItoDiffusion ((X k) t ω i)) hKa hKc) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
        (fun r : ℝ => laguerreItoDrift n d θ ((X k) r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ T i, (X k) T ω i = (fun _ω : Ω => laguerreStrictInitialState n x k) ω i+
        (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ ((X k) r.toNNReal ω) i)+(W k) T ω i) ∧
      (∀ i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T ∧
        (fun ω => (X k) T ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ ((X k) r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ T, Integrable (fun ω => laguerreTrace n ((X k) T ω)) P ∧
        (∫ ω, laguerreTrace n ((X k) T ω) ∂P) ≤ (laguerreTrace n (laguerreStrictInitialState n x k))+laguerreTraceDimension n d θ*(T : ℝ)) ∧
      ∀ i T, Integrable (fun z => horizonIntegrand
        (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T z^2) (volume.prod P) ∧
        (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T z^2 ∂volume.prod P) ≤
          4*(T : ℝ)*((laguerreTrace n (laguerreStrictInitialState n x k))+laguerreTraceDimension n d θ*(T : ℝ))) ∧
      Y = vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧ (Y 0 =ᵐ[P] fun _ω : Ω => x) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
        (∀ i, 0 ≤ Y t ω i) ∧ Monotone (Y t ω) ∧ Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
      (∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
        ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k) ∧
      (∀ k T, Integrable (fun ω => ∑ i, |X k T ω i-Y T ω i|) P ∧
        (∫ ω, ∑ i, |X k T ω i-Y T ω i| ∂P) ≤ 2*(n : ℝ)^2*(1/16 : ℝ)^k) ∧
      (∀ T, Integrable (fun ω => laguerreTrace n (Y T ω)) P ∧
        (∫ ω, laguerreTrace n (Y T ω) ∂P) ≤ laguerreTrace n x+(n : ℝ)^2+laguerreTraceDimension n d θ*(T : ℝ)) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion (Y t ω i)) T ∧
          (fun ω => J T ω i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i) =ᵐ[P] fun _ => 0) ∧
        (∀ T, (∫ ω, J T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, J T ω i ^ 2 ∂P) ≤ (4*(T : ℝ)*(laguerreTrace n x+(n : ℝ)^2+laguerreTraceDimension n d θ*(T : ℝ)))) ∧
      (∀ i, ∃ (hKa : StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion (Y t ω i)))
        (hKc : ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion (Y t ω i))),
        (fun t ω => J t ω i) = continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => laguerreItoDiffusion (Y t ω i)) hKa hKc) ∧
      (∀ i T, Integrable (fun z => horizonIntegrand
        (fun t ω => laguerreItoDiffusion (Y t ω i)) T z ^ 2) (volume.prod P) ∧
        (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) T z ^ 2
          ∂volume.prod P) ≤ (4*(T : ℝ)*(laguerreTrace n x+(n : ℝ)^2+laguerreTraceDimension n d θ*(T : ℝ)))) ∧
      ∀ i T,
        (∀ k, (∫ ω, (W k T ω i-J T ω i)^2 ∂P) ≤ 4*(T : ℝ)*(2*(n : ℝ)^2*(1/16 : ℝ)^k)) ∧
        Tendsto (fun k => ∫ ω, (W k T ω i-J T ω i)^2 ∂P) atTop (𝓝 0) ∧
        TendstoInMeasure P (fun k ω => W k T ω i) atTop (fun ω => J T ω i) := by
  obtain ⟨X,W,hsol,Y,hraw,hYa,hY0,hYcommon,hinc⟩ := exists_weak_start_laguerre_path_limit
    n B hB ℱ hBa hind hcross hjoint d θ hd hθ x hxo hxn
  have hdata (k : ℕ) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧
      (X k 0 =ᵐ[P] fun _ω : Ω => laguerreStrictInitialState n x k) ∧
      (∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i) ∧
      (∀ᵐ ω ∂P, ∀ t, Monotone (X k t ω)) ∧
      (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
        (fun r : ℝ => laguerreItoDrift n d θ (X k r.toNNReal ω) i) volume s t) ∧
      ∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion (X k t ω i)) S ∧
        (fun ω => X k S ω i-X k 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift n d θ (X k r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    rcases hsol k with ⟨hXa,hXc,h0,hstate,_hWa,_hWc,_hcoord,_hcan,hXd,_hrec,hXI,_hTrace,_hEnergy⟩
    refine ⟨hXa,hXc,h0,hstate.mono (fun _ h t => (h t).1),
      hstate.mono (fun _ h t => (h t).2.monotone),?_,hXd,hXI⟩
    filter_upwards [hstate] with ω h
    exact Eventually.of_forall fun r => (h r.toNNReal).2.injective
  have hYc := hYcommon.mono fun _ h => h.1
  have hYn := hYcommon.mono fun _ h t => (h.2 t).1
  have hconv := hYcommon.mono fun _ h t => (h.2 t).2.2
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  have herror := laguerre_source_weak_limit_l1 n d θ hθ0 B hB ℱ hBa hind x X Y
    (fun k => (hdata k).1) (fun k => (hdata k).2.1) (fun k => (hdata k).2.2.1)
    (fun k => (hdata k).2.2.2.1) (fun k => (hdata k).2.2.2.2.1)
    (fun k => (hdata k).2.2.2.2.2.1) (fun k => (hdata k).2.2.2.2.2.2.1)
    (fun k => (hdata k).2.2.2.2.2.2.2) hconv
  let A := fun (T : ℝ≥0) => laguerreTrace n x+(n : ℝ)^2+laguerreTraceDimension n d θ*(T : ℝ)
  let C := fun (T : ℝ≥0) => 4*(T : ℝ)*A T
  let e := fun k : ℕ => 2*(n : ℝ)^2*(1/16 : ℝ)^k
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/16) (by norm_num : (1/16 : ℝ)<1)).const_mul (2*(n : ℝ)^2)
  have hWH (k i T) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    rcases hsol k with ⟨_a,_c,_z,_s,_wa,_wc,hcoord,_can,_d,_r,_xi,_tr,_en⟩
    exact (hcoord i).2.2.1 T
  have hTrace (k T) : Integrable (fun ω => laguerreTrace n (X k T ω)) P ∧
      (∫ ω, laguerreTrace n (X k T ω) ∂P) ≤ A T := by
    rcases hsol k with ⟨_a,_c,_z,_s,_wa,_wc,_co,_can,_d,_r,_xi,htr,_en⟩
    refine ⟨(htr T).1,(htr T).2.trans ?_⟩
    exact add_le_add (laguerreStrictInitialState_trace_bound n x k) le_rfl
  have hBound (k i T) : (∫ z, horizonIntegrand
      (fun t ω => laguerreItoDiffusion (X k t ω i)) T z^2 ∂volume.prod P) ≤ C T := by
    rcases hsol k with ⟨_a,_c,_z,_s,_wa,_wc,_co,_can,_d,_r,_xi,_tr,hen⟩
    exact (hen i T).2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (laguerreStrictInitialState_trace_bound n x k) le_rfl) (by positivity))
  obtain ⟨J,hJa,hJc,hJcoord,hJcan,hYenergy,hJlim⟩ := exists_laguerre_weak_limit_noise
    n B hB ℱ hBa hind X W Y (fun k => (hdata k).1) hYa hYc
    (fun k => (hdata k).2.2.2.1) hYn hconv hWH C hBound e he herror
  have hYtrace (T : ℝ≥0) : Integrable (fun ω => laguerreTrace n (Y T ω)) P ∧
      (∫ ω, laguerreTrace n (Y T ω) ∂P) ≤ A T := by
    apply nonnegative_ae_limit_integrable_of_uniform_integral_bound P
      (fun k ω => laguerreTrace n (X k T ω)) (fun ω => laguerreTrace n (Y T ω))
      (fun k => (hTrace k T).1)
      (fun k => (hdata k).2.2.2.1.mono fun _ h => laguerreTrace_nonneg n _ (h T))
      (hYn.mono fun _ h => laguerreTrace_nonneg n _ (h T)) _ _ (fun k => (hTrace k T).2)
    exact hconv.mono fun _ h => ((laguerreTrace_continuous n).tendsto _).comp (h T)
  exact ⟨X,W,Y,J,hsol,hraw,hYa,hY0,hYcommon,hinc,herror,hYtrace,hJa,hJc,hJcoord,hJcan,hYenergy,hJlim⟩

end LaguerreGeneral.Internal
