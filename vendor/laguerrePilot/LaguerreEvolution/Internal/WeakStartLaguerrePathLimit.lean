module

public import LaguerreEvolution.Internal.FastStrictStartLaguerreFamily
public import LaguerreEvolution.Internal.LaguerreWeakPathLimitFromControl
public import LaguerreEvolution.Internal.LaguerreSourceNoiseEnergy
import Mathlib.Tactic

/-! Actual common continuous weak-start Laguerre limits, constructed from the
strict source families and the actual synchronous sign-noise energy bound. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_laguerre_path_limit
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
    ∃ X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ, (∀ k : ℕ,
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
      ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
        Y = vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧ (Y 0 =ᵐ[P] fun _ω : Ω => x) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
          (∀ i, 0 ≤ Y t ω i) ∧ Monotone (Y t ω) ∧
          Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        ∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
          ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
  obtain ⟨X,W,hsol⟩ := exists_fast_strict_start_laguerre_family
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
  have hD0 (k : ℕ) : Integrable (fun ω => ∑ i, |X (k+1) 0 ω i-X k 0 ω i|) P := by
    have heq : (fun ω => ∑ i, |X (k+1) 0 ω i-X k 0 ω i|) =ᵐ[P]
        (fun _ω : Ω => ∑ i, |laguerreStrictInitialState n x (k+1) i-laguerreStrictInitialState n x k i|) := by
      filter_upwards [(hdata (k+1)).2.2.1,(hdata k).2.2.1] with ω hx hy
      simp only [hx,hy]
    exact (integrable_congr heq).mpr (integrable_const _)
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  choose I _hcoord _hMa hMm hMc hM2 _hmean hpath henergy using fun k =>
    exists_laguerre_synchronous_l1_path_control_with_energy n d θ hθ0 B hB ℱ hBa hind
      (X (k+1)) (X k) (hdata (k+1)).1 (hdata k).1
      (hdata (k+1)).2.1 (hdata k).2.1
      (hdata (k+1)).2.2.2.1 (hdata k).2.2.2.1
      (hdata (k+1)).2.2.2.2.1 (hdata k).2.2.2.2.1
      (hdata (k+1)).2.2.2.2.2.1 (hdata k).2.2.2.2.2.1
      (hdata (k+1)).2.2.2.2.2.2.1 (hdata k).2.2.2.2.2.2.1
      (hdata (k+1)).2.2.2.2.2.2.2 (hdata k).2.2.2.2.2.2.2 (hD0 k)
  let M := fun k => finiteItoDriverSum (I k) Finset.univ
  obtain ⟨Y,hraw,hYa,hY0,hYcommon,hinc⟩ := laguerre_weak_start_path_limit_of_l1_control
    ℱ n x X (fun k => (hdata k).1) (fun k => (hdata k).2.1) (fun k => (hdata k).2.2.1)
    (fun k => by
      filter_upwards [(hdata k).2.2.2.1,(hdata k).2.2.2.2.1] with ω hn ho t
      exact ⟨hn t,ho t⟩) M hMm hMc hM2 hpath henergy
  exact ⟨X,W,hsol,Y,hraw,hYa,hY0,hYcommon,hinc⟩

end LaguerreGeneral.Internal
