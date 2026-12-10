module

public import LaguerreEvolution.Internal.LaguerreGapTraceSensor
public import LaguerreEvolution.Internal.LaguerreStoppedAbsoluteDifference
public import LaguerreEvolution.Internal.LaguerreStoppedL1Expectation
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
public import LaguerreEvolution.Internal.RegularizedJacobiL1Bound
import Mathlib.Tactic

/-! Actual stopped L¹ Gronwall comparison for different Laguerre spatial/gap cutoffs.
Every stopped mean, time interchange and local drift bound is produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_stopped_l1_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ R Q δ ε η : ℝ) (hR : 0 ≤ R) (hRS : R ≤ Q)
    (hδ : 0 < δ) (hε : 0 < ε) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hY : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip Q (Y t ω i))) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ Q ε (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) (h0 : X 0=ᵐ[P] Y 0)
    (hgap0 : ∀ᵐ ω ∂P,∀ i j,i ≠ j → η ≤ |X 0 ω i-X 0 ω j|)
    (htrace0 : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω) ≤ R) :
    let f := fun t ω => min (laguerreTraceGapSensor n R η (X t ω)) (laguerreTraceGapSensor n R η (Y t ω))
    let L := 2 * |θ| * n * (6*R/δ^2+8*R^3/δ^4)
    ∀ (m : ℕ) (T t : ℝ≥0),t ≤ T →
      (∫ ω,∑ i,|X (min t (boundedClosedExitTime f T ω)) ω i-
        Y (min t (boundedClosedExitTime f T ω)) ω i| ∂P) ≤
      (n/(m+1 : ℝ)+n*(12/(m+1 : ℝ))*T)*Real.exp (n*L*t) := by
  dsimp only
  intro m T t ht
  let f := fun t ω => min (laguerreTraceGapSensor n R η (X t ω)) (laguerreTraceGapSensor n R η (Y t ω))
  let ρ := boundedClosedExitTime f T
  let L := 2 * |θ| * n * (6*R/δ^2+8*R^3/δ^4)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let U := fun s ω => ∑ i,|X (min s (ρ ω)) ω i-Y (min s (ρ ω)) ω i|
  let D := fun s => ∫ ω,U s ω ∂P
  let A := n/(m+1 : ℝ)+n*(12/(m+1 : ℝ))*T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hfa : StronglyAdapted ℱ f := laguerre_common_trace_gap_sensor_stronglyAdapted ℱ n R η X Y hXa hYa
  have hfc : ∀ᵐ ω ∂P,Continuous (fun s => f s ω) :=
    laguerre_common_trace_gap_sensor_continuous_paths n R η X Y hXc hYc
  have hcaps : ∀ᵐ ω ∂P,∀ s,
      (X (min s (ρ ω)) ω ∈ Icc (0 : Fin n → ℝ) (fun _ => R)) ∧
      (Y (min s (ρ ω)) ω ∈ Icc (0 : Fin n → ℝ) (fun _ => R)) := by
    filter_upwards [hXc,hYc,hX,hY,h0,hgap0,htrace0] with ω hx hy hxn hyn hz hg ht s
    have hY0 : (∀ i j,i ≠ j → η ≤ |Y 0 ω i-Y 0 ω j|) ∧ laguerreTrace n (Y 0 ω) ≤ R := by
      simpa only [← hz] using And.intro hg ht
    have hh := laguerre_common_trace_gap_exit_cap n R η X Y T ω hx hy ⟨hg,ht⟩ hY0
      (min s (ρ ω)) (min_le_right _ _)
    exact ⟨⟨hxn _,fun i => (laguerreTrace_coordinate_le n _ (hxn _) i).trans hh.1.2⟩,
      ⟨hyn _,fun i => (laguerreTrace_coordinate_le n _ (hyn _) i).trans hh.2.2⟩⟩
  have hE := trace_cap_closed_exit_l1_expectation_and_time_integral ℱ f hfa hfc n R hR
    X Y hXa hYa hXc hYc T (hcaps.mono fun _ h s => (h s).1) (hcaps.mono fun _ h s => (h s).2)
  have hDU := hE.2
  have hUi (s : ℝ≥0) : Integrable (U s) P := hE.1 s
  have hDn (s : ℝ≥0) : 0 ≤ D s := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdx (i : Fin n) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hXc] with ω hx s t
    exact (((((continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous).comp hx).comp
      continuous_real_toNNReal).intervalIntegrable s t)
  have hdy (i : Fin n) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => laguerreDriftRegularization n d θ Q ε (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hYc] with ω hy s t
    exact (((((continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ Q ε (hR.trans hRS) hε).continuous).comp hy).comp
      continuous_real_toNNReal).intervalIntegrable s t)
  have hnoise (i : Fin n) : ∀ᵐ ω ∂P,∀ T s,s < boundedClosedExitTime f T ω →
      (laguerreItoDiffusion (laguerreClip R (X s ω i))-laguerreItoDiffusion (laguerreClip Q (Y s ω i)))^2 ≤
        4*|X s ω i-Y s ω i| := by
    filter_upwards [hX,hY] with ω hx hy T s hs
    exact laguerre_clipped_source_diffusion_sub_sq_le_before_common_trace_gap_exit n R Q η hRS X Y
      T s ω (hx s) (hy s) hs i
  choose I _hIa hIm hIc _hI2 hmean hpath using fun i =>
    laguerre_cutoff_stopped_absolute_difference_bound (hB i) ℱ (hBa i) (hind i) R Q hR (hR.trans hRS)
      (fun s ω => X s ω i) (fun s ω => Y s ω i)
      (fun s ω => laguerreDriftRegularization n d θ R δ (X s ω) i)
      (fun s ω => laguerreDriftRegularization n d θ Q ε (Y s ω) i)
      (fun s => (continuous_apply i).comp_stronglyMeasurable (hXa s))
      (fun s => (continuous_apply i).comp_stronglyMeasurable (hYa s))
      (hXc.mono fun _ h => (continuous_apply i).comp h)
      (hYc.mono fun _ h => (continuous_apply i).comp h) (hdx i) (hdy i) (hXI i) (hYI i) f (hnoise i) m
  have hvol (s : ℝ≥0) (hs : s ≤ T) : D s ≤ A+(n*L)*(∫ r in Ioc (0 : ℝ) (s : ℝ),D r.toNNReal) := by
    have hIs (i : Fin n) := continuous_martingale_closed_exit_prefix_mean ℱ f hfa hfc
      (I i) (hIm i) (hIc i) T s hs
    let J := fun ω => ∑ i,I i (min s (ρ ω)) ω
    have hJi : Integrable J P := integrable_finsetSum _ fun i _ => (hIs i).1
    have hJmean : (∫ ω,J ω ∂P)=0 := by
      rw [integral_finsetSum _ (fun i _ => (hIs i).1)]
      simp only [fun i => (hIs i).2.trans (hmean i 0),Finset.sum_const_zero]
    let V := fun ω => ∫ r in Ioc (0 : ℝ) (s : ℝ),U r.toNNReal ω
    have hVi : Integrable V P := (hDU.2 s).1
    have hp : ∀ᵐ ω ∂P,U s ω ≤ J ω+(n*L)*V ω+A := by
      filter_upwards [ae_all_iff.mpr hpath,hXc,hYc,hY,h0] with ω hi hx hy hycube hz
      let τ := min s (ρ ω)
      have hτT : (τ : ℝ) ≤ T := NNReal.coe_le_coe.mpr ((min_le_left _ _).trans hs)
      have hEτ := mul_le_mul_of_nonneg_left hτT (show (0 : ℝ) ≤ 12/(m+1 : ℝ) by positivity)
      have hp_i (i : Fin n) : |X τ ω i-Y τ ω i| ≤ I i τ ω+L*V ω+(12/(m+1 : ℝ))*T+1/(m+1 : ℝ) := by
        have h := hi i T s hs
        dsimp only at h
        have hz_i := congrFun hz i
        have hd := laguerre_cutoff_prefix_drift_abs_integral_bound n d θ R Q δ ε η hR hδ hε hRS hδη hεη
          X Y T s ω hx hy hycube i
        change (∫ r in Ioc (0 : ℝ) (τ : ℝ),|laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i-
          laguerreDriftRegularization n d θ Q ε (Y r.toNNReal ω) i|) ≤ L*V ω at hd
        rw [hz_i,sub_self,abs_zero,zero_add] at h
        linarith only [h,hd,hEτ]
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp_i i)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      calc
        _ ≤ (∑ i,I i τ ω)+n*(L*V ω)+n*((12/(m+1 : ℝ))*T)+n*(1/(m+1 : ℝ)) := hh
        _ = _ := by dsimp only [J,A]; ring
    have h01 : Integrable (fun ω => J ω+(n*L)*V ω) P := hJi.add (hVi.const_mul (n*L))
    have he := integral_mono_ae (hUi s) (h01.add (integrable_const A)) hp
    simp only [Pi.add_apply] at he
    rw [integral_add h01 (integrable_const _),integral_add hJi (hVi.const_mul _),
      integral_const_mul,hJmean,(hDU.2 s).2,integral_const] at he
    simp only [zero_add,probReal_univ,one_smul] at he
    change D s ≤ _ at he
    linarith only [he]
  have hgr := continuous_volterra_le_exp (fun r : ℝ => D r.toNNReal)
    (hDU.1.comp continuous_real_toNNReal) A (n*L) T hA (by positivity)
    (fun r _ => hDn r.toNNReal)
    (by
      intro r hr
      have h := hvol r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      have he : (r.toNNReal : ℝ)=r := Real.coe_toNNReal _ hr.1
      rw [he] at h
      rw [intervalIntegral.integral_of_le hr.1]
      exact h)
  have h := hgr t ⟨t.coe_nonneg,ht⟩
  simpa only [Real.toNNReal_coe,D,U,ρ,f,L,A] using h


end LaguerreGeneral.Internal
