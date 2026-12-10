module

public import LaguerreEvolution.Internal.JacobiGapExitDriftControl
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
public import LaguerreEvolution.Internal.RegularizedJacobiL1Bound
import Mathlib.Tactic

/-! Actual stopped L¹ Gronwall comparison for different Jacobi drift cutoffs.
Every stopped mean, time interchange and local drift bound is produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_cutoff_stopped_l1_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (d : ℕ)
    (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ ε (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) (h0 : X 0=ᵐ[P] Y 0) :
    let f := fun t ω => min (jacobiGapSensor d η (X t ω)) (jacobiGapSensor d η (Y t ω))
    let L := 2 * |θ| * (|a+b|+d*(6/δ^2+8/δ^4))
    ∀ (m : ℕ) (T t : ℝ≥0),t ≤ T →
      (∫ ω,∑ i,|X (min t (boundedClosedExitTime f T ω)) ω i-
        Y (min t (boundedClosedExitTime f T ω)) ω i| ∂P) ≤
      (d/(m+1 : ℝ)+d*(12/(m+1 : ℝ))*T)*Real.exp (d*L*t) := by
  dsimp only
  intro m T t ht
  let f := fun t ω => min (jacobiGapSensor d η (X t ω)) (jacobiGapSensor d η (Y t ω))
  let ρ := boundedClosedExitTime f T
  let L := 2 * |θ| * (|a+b|+d*(6/δ^2+8/δ^4))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let U := fun s ω => ∑ i,|X (min s (ρ ω)) ω i-Y (min s (ρ ω)) ω i|
  let D := fun s => ∫ ω,U s ω ∂P
  let A := d/(m+1 : ℝ)+d*(12/(m+1 : ℝ))*T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hfa : StronglyAdapted ℱ f := jacobi_common_gap_sensor_stronglyAdapted ℱ d η X Y hXa hYa
  have hfc : ∀ᵐ ω ∂P,Continuous (fun s => f s ω) :=
    jacobi_common_gap_sensor_continuous_paths d η X Y hXc hYc
  have hDU := unitCube_closed_exit_l1_expectation_and_time_integral ℱ f hfa hfc
    d X Y hXa hYa hXc hYc hX hY T
  have hUi (s : ℝ≥0) : Integrable (U s) P := by
    have hxm := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc d X hXa hXc T s
    have hym := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc d Y hYa hYc T s
    have hm : AEStronglyMeasurable (U s) P := Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      continuous_abs.comp_aestronglyMeasurable
        (((continuous_apply i).comp_aestronglyMeasurable hxm).sub
          ((continuous_apply i).comp_aestronglyMeasurable hym))
    apply (integrable_const (d : ℝ)).mono' hm
    filter_upwards [hX,hY] with ω hx hy
    have hb := unitCube_l1_distance_bound d (X (min s (ρ ω)) ω) (Y (min s (ρ ω)) ω) (hx _) (hy _)
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  have hDn (s : ℝ≥0) : 0 ≤ D s := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdx (i : Fin d) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hXc] with ω hx s t
    exact ((((jacobiDriftRegularization_lipschitz d a b θ δ hδ i).continuous.comp hx).comp
      continuous_real_toNNReal).intervalIntegrable s t)
  have hdy (i : Fin d) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => jacobiDriftRegularization d a b θ ε (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hYc] with ω hy s t
    exact ((((jacobiDriftRegularization_lipschitz d a b θ ε hε i).continuous.comp hy).comp
      continuous_real_toNNReal).intervalIntegrable s t)
  choose I _hIa hIm hIc _hI2 _hIH hmean hpath using fun i =>
    regularized_jacobi_absolute_difference_bound (hB i) ℱ (hBa i) (hind i) 0 0 le_rfl le_rfl
      (fun s ω => X s ω i) (fun s ω => Y s ω i)
      (fun s ω => jacobiDriftRegularization d a b θ δ (X s ω) i)
      (fun s ω => jacobiDriftRegularization d a b θ ε (Y s ω) i)
      (fun s => (continuous_apply i).comp_stronglyMeasurable (hXa s))
      (fun s => (continuous_apply i).comp_stronglyMeasurable (hYa s))
      (hXc.mono fun _ h => (continuous_apply i).comp h)
      (hYc.mono fun _ h => (continuous_apply i).comp h) (hdx i) (hdy i)
      (by simpa only [jacobiNoiseRegularization_zero_scale] using hXI i)
      (by simpa only [jacobiNoiseRegularization_zero_scale] using hYI i) m
  have hvol (s : ℝ≥0) (hs : s ≤ T) : D s ≤ A+(d*L)*(∫ r in Ioc (0 : ℝ) (s : ℝ),D r.toNNReal) := by
    have hIs (i : Fin d) := continuous_martingale_closed_exit_prefix_mean ℱ f hfa hfc
      (I i) (hIm i) (hIc i) T s hs
    let J := fun ω => ∑ i,I i (min s (ρ ω)) ω
    have hJi : Integrable J P := integrable_finsetSum _ fun i _ => (hIs i).1
    have hJmean : (∫ ω,J ω ∂P)=0 := by
      rw [integral_finsetSum _ (fun i _ => (hIs i).1)]
      simp only [fun i => (hIs i).2.trans (hmean i 0),Finset.sum_const_zero]
    let V := fun ω => ∫ r in Ioc (0 : ℝ) (s : ℝ),U r.toNNReal ω
    have hVi : Integrable V P := (hDU.2 s).1
    have hp : ∀ᵐ ω ∂P,U s ω ≤ J ω+(d*L)*V ω+A := by
      filter_upwards [ae_all_iff.mpr hpath,hXc,hYc,hY,h0] with ω hi hx hy hycube hz
      let τ := min s (ρ ω)
      have hτT : (τ : ℝ) ≤ T := NNReal.coe_le_coe.mpr ((min_le_left _ _).trans hs)
      have hEτ := mul_le_mul_of_nonneg_left hτT (show (0 : ℝ) ≤ 12/(m+1 : ℝ) by positivity)
      have hp_i (i : Fin d) : |X τ ω i-Y τ ω i| ≤ I i τ ω+L*V ω+(12/(m+1 : ℝ))*T+1/(m+1 : ℝ) := by
        have h := hi i τ
        simp only [mul_zero,zero_mul,add_zero] at h
        have hz_i := congrFun hz i
        have hd := jacobi_cutoff_prefix_drift_abs_integral_bound d a b θ δ ε η hδ hε hδη hεη
          X Y T s ω hx hy hycube i
        change (∫ r in Ioc (0 : ℝ) (τ : ℝ),|jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i-
          jacobiDriftRegularization d a b θ ε (Y r.toNNReal ω) i|) ≤ L*V ω at hd
        rw [hz_i,sub_self,abs_zero,zero_add] at h
        linarith only [h,hd,hEτ]
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp_i i)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      calc
        _ ≤ (∑ i,I i τ ω)+d*(L*V ω)+d*((12/(m+1 : ℝ))*T)+d*(1/(m+1 : ℝ)) := hh
        _ = _ := by dsimp only [J,A]; ring
    have h01 : Integrable (fun ω => J ω+(d*L)*V ω) P := hJi.add (hVi.const_mul (d*L))
    have he := integral_mono_ae (hUi s) (h01.add (integrable_const A)) hp
    simp only [Pi.add_apply] at he
    rw [integral_add h01 (integrable_const _),integral_add hJi (hVi.const_mul _),
      integral_const_mul,hJmean,(hDU.2 s).2,integral_const] at he
    simp only [zero_add,probReal_univ,one_smul] at he
    change D s ≤ _ at he
    linarith only [he]
  have hgr := continuous_volterra_le_exp (fun r : ℝ => D r.toNNReal)
    (hDU.1.comp continuous_real_toNNReal) A (d*L) T hA (by positivity)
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
