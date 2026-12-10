module

public import LaguerreEvolution.Internal.LaguerreCollisionOccupation
public import LaguerreEvolution.Internal.LaguerreGoodTimeNoncollision
public import LaguerreEvolution.Internal.LaguerreSourceCoordinateEquation
public import LaguerreEvolution.Internal.LaguerreLimitDriftIntegrability
public import LaguerreEvolution.Internal.WeakStartLaguerreNoiseLimit
public import LaguerreEvolution.Internal.LaguerreTraceExponentialWeakLimit
public import LaguerreEvolution.Internal.LaguerreMomentFlow
public import LaguerreEvolution.Internal.JacobiWeakSourceAssembly
import Mathlib.Tactic

/-! Actual weak-start Laguerre source solution on the original Brownian basis.
The path/noise family is chosen once, before occupation, entrance, source
reconstruction, and exponential moments are proved for that same limit. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_laguerre_source_sde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : Fin n → ℝ) (hxo : Monotone x) (hxn : ∀ i, 0 ≤ x i) :
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ, (Y 0 =ᵐ[P] fun _ω : Ω => x) ∧
    StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω) ∧ ∀ i, 0 ≤ Y t ω i) ∧
    (∀ᵐ ω ∂P, ∀ t, 0 < t → StrictMono (Y t ω)) ∧
    StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
    (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
      (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
      ∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
        (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
    (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t) ∧
    (∀ᵐ ω ∂P, ∀ t i, Y t ω i=Y 0 ω i+J t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),laguerreItoDrift n d θ (Y r.toNNReal ω) i) ∧
    (∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (Y r.toNNReal ω) i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω)) ∧
    HasUniformExponentialTraceMoments n P Y := by
  obtain ⟨X,W,Y,J,hsol,_hYdef,hYa,hY0,hcommon,_hinc,_herror,_hYtrace,
      hJa,hJc,hJcoord,_hJcan,_hJE,_hWlim⟩ :=
    exists_weak_start_laguerre_path_noise_limit n B hB ℱ hBa hind hcross hjoint d θ hd hθ x hxo hxn
  have hXa (k) := (hsol k).1
  have hXc (k) := (hsol k).2.1
  have hX0 (k) := (hsol k).2.2.1
  have hstate (k) := (hsol k).2.2.2.1
  have hXd (k) := (hsol k).2.2.2.2.2.2.2.2.1
  have hXI (k) := (hsol k).2.2.2.2.2.2.2.2.2.2.1
  have hRawTrace (k) := (hsol k).2.2.2.2.2.2.2.2.2.2.2.1
  have hXn (k) : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i :=
    (hstate k).mono fun _ h t => (h t).1
  have hXs (k) : ∀ᵐ ω ∂P, ∀ t, StrictMono (X k t ω) :=
    (hstate k).mono fun _ h t => (h t).2
  have hXo (k) : ∀ᵐ ω ∂P, ∀ t, Monotone (X k t ω) :=
    (hXs k).mono fun _ h t => (h t).monotone
  have hsep (k) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (X k r.toNNReal ω) :=
    (hXs k).mono fun _ h => Eventually.of_forall fun r => (h r.toNNReal).injective
  have hWmart (k i) := ((hsol k).2.2.2.2.2.2.1 i).1
  have hWH (k i T) := ((hsol k).2.2.2.2.2.2.1 i).2.2.1 T
  have hEq (k) : ∀ᵐ ω ∂P, ∀ t i, X k t ω i=X k 0 ω i+W k t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ), laguerreItoDrift n d θ (X k r.toNNReal ω) i := by
    rcases hsol k with ⟨_ha,_hc,h0,_hs,_hWa,_hWc,_hcoord,_hcan,_hd,hrec,_hXI,_hT,_hE⟩
    filter_upwards [h0,hrec] with ω hz hr t i
    have hi := hr t i
    rw [hz]
    linarith only [hi]
  let A := fun T : ℝ≥0 => laguerreTrace n x+(n : ℝ)^2+laguerreTraceDimension n d θ*(T : ℝ)
  have hTrace (k T) : Integrable (fun ω => laguerreTrace n (X k T ω)) P ∧
      (∫ ω, laguerreTrace n (X k T ω) ∂P) ≤ A T := by
    refine ⟨(hRawTrace k T).1,(hRawTrace k T).2.trans ?_⟩
    exact add_le_add (laguerreStrictInitialState_trace_bound n x k) le_rfl
  have hYc := hcommon.mono fun _ h => h.1
  have hYn := hcommon.mono fun _ h t => (h.2 t).1
  have hYo := hcommon.mono fun _ h t => (h.2 t).2.1
  have hlim := hcommon.mono fun _ h t => (h.2 t).2.2
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ
  have hocc := laguerre_source_limit_collision_occupation_zero n B hB ℱ hBa hind hcross hjoint
    d θ hd hθ X W Y hXa hXc hXn hXs hWmart hWH hEq A hTrace
    (fun t => ((hYa t).mono (ℱ.le t)).aestronglyMeasurable) hYc hYn hYo hlim
  have horder := laguerre_positive_time_strict_order_of_source_limit_and_occupation
    n d θ B hB ℱ hBa hind hcross hjoint X hXa hXc hXn hsep hXd hXI
    Y hYa hYc hYn hlim hθ hocc hYo
  have hYsep := horder.mono fun _ h t ht => (h t ht).injective
  have hL1 := (laguerre_source_limit_drift_integrable n B hB ℱ hBa hind d θ hd hθ0
    X W Y hXa hXc hXn hXs hWmart hWH hEq A hTrace hYc hYsep hlim).2
  have hYd (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t :=
    hL1.mono fun ω h => intervalIntegrable_of_nonnegative_Ioc_integrable
      (fun t => laguerreItoDrift n d θ (Y t ω) i) (fun S => h S i)
  have hJI (i S) := (hJcoord i).2.2.1 S
  have hYeq := laguerre_coordinate_equation_of_source_limit n d θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hXn hsep hXd hXI Y hYa hYc hYn hlim hYsep J hJc hJI hL1
  have hResidual (i S) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (Y r.toNNReal ω) i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H,hH,hJ⟩ := hJI i S
    refine ⟨H,hH,?_⟩
    filter_upwards [hYeq,hJ] with ω heq hj
    linarith only [heq S i,hj]
  have hExp : HasUniformExponentialTraceMoments n P Y := by
    apply uniform_exponential_trace_moments_of_geometric_bound n P Y
      (laguerreTrace n x+(n : ℝ)^2) (laguerreTraceDimension n d θ+2)
      (add_nonneg (laguerreTrace_nonneg n x hxn) (sq_nonneg _))
      (by have hh := laguerreTraceDimension_nonneg n d θ hd hθ0; linarith only [hh])
    intro T ε hε hεT
    exact laguerre_strict_approximation_limit_trace_exponential_moment n d θ hd hθ B hB ℱ hBa hind hcross hjoint
      x hxo hxn X hXa hXc hX0 hXn hXo hsep hXd hXI Y T (hlim.mono fun _ h => h T) ε hε hεT
  exact ⟨Y,J,hY0,hYa,hYc,hcommon.mono (fun _ h t => ⟨(h.2 t).2.1,(h.2 t).1⟩),
    horder,hJa,hJc,(fun i => ⟨(hJcoord i).1,(hJcoord i).2.1,hJI i⟩),hYd,hYeq,hResidual,hocc,hExp⟩

end LaguerreGeneral.Internal
