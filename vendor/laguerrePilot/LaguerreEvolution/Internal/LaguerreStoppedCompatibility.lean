module

public import LaguerreEvolution.Internal.LaguerreStoppedL1Bound
public import LaguerreEvolution.Internal.JacobiL1ErrorSmallness
import Mathlib.Tactic

/-! Actual same-driver compatibility through common trace/gap exits, with ONE event
for ALL real horizons and times via countable natural horizons. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_common_trace_gap_exit_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∀ᵐ ω ∂P,∀ T t,X (min t (boundedClosedExitTime f T ω)) ω=Y (min t (boundedClosedExitTime f T ω)) ω := by
  dsimp only
  let f := fun t ω => min (laguerreTraceGapSensor n R η (X t ω)) (laguerreTraceGapSensor n R η (Y t ω))
  let L := 2 * |θ| * n * (6*R/δ^2+8*R^3/δ^4)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hfa : StronglyAdapted ℱ f := laguerre_common_trace_gap_sensor_stronglyAdapted ℱ n R η X Y hXa hYa
  have hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω) :=
    laguerre_common_trace_gap_sensor_continuous_paths n R η X Y hXc hYc
  have hcommon (T : ℝ≥0) : ∀ᵐ ω ∂P,∀ t,
      X (min t (boundedClosedExitTime f T ω)) ω=Y (min t (boundedClosedExitTime f T ω)) ω := by
    let ρ := boundedClosedExitTime f T
    let U := fun t ω => ∑ i,|X (min t (ρ ω)) ω i-Y (min t (ρ ω)) ω i|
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
    have hUi (t : ℝ≥0) : Integrable (U t) P := hE.1 t
    have hDt (t : ℝ≥0) (ht : t ≤ T) : U t=ᵐ[P] fun _ => (0 : ℝ) := by
      have hn (ω) : 0 ≤ U t ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hz : (∫ ω,U t ω ∂P)=0 := by
        apply le_antisymm ?_ (integral_nonneg hn)
        by_contra hnot
        have hp : 0 < ∫ ω,U t ω ∂P := lt_of_not_ge hnot
        obtain ⟨m,τ,hτ,hsmall⟩ := jacobi_l1_error_two_scale_small n L T
          ((∫ ω,U t ω ∂P)/2) T.coe_nonneg (half_pos hp)
        let A := n/(m+1 : ℝ)+n*(12/(m+1 : ℝ))*T
        have hA : 0 ≤ A := by dsimp only [A]; positivity
        have hs : A*Real.exp (n*L*T) < (∫ ω,U t ω ∂P)/2 := by
          simpa only [A,add_zero,mul_zero,zero_mul] using
            hsmall 0 0 le_rfl le_rfl hτ.le hτ.le
        have hb := laguerre_cutoff_stopped_l1_bound n B hB ℱ hBa hind d θ R Q δ ε η hR hRS hδ hε hδη hεη
          X Y hXa hYa hXc hYc hX hY hXI hYI h0 hgap0 htrace0 m T t ht
        change (∫ ω,U t ω ∂P) ≤ A*Real.exp (n*L*t) at hb
        have he : Real.exp (n*L*t) ≤ Real.exp (n*L*T) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg n) hL))
        have hh := hb.trans_lt ((mul_le_mul_of_nonneg_left he hA).trans_lt hs)
        linarith only [hh,hp]
      exact (integral_eq_zero_iff_of_nonneg hn (hUi t)).mp hz
    have hDtall (t : ℝ≥0) : U t=ᵐ[P] fun _ => (0 : ℝ) := by
      have heval : U (min t T)=U t := by
        funext ω
        dsimp only [U,ρ]
        simp only [min_assoc,min_eq_right (boundedClosedExitTime_le f T ω)]
      simpa only [heval] using hDt (min t T) (min_le_right _ _)
    have hUc : ∀ᵐ ω ∂P,Continuous (fun t => U t ω) := by
      filter_upwards [hXc,hYc] with ω hx hy
      apply continuous_finsetSum
      intro i _hi
      exact ((((continuous_apply i).comp hx).comp (continuous_id.min continuous_const)).sub
        (((continuous_apply i).comp hy).comp (continuous_id.min continuous_const))).abs
    have hc := continuous_process_indistinguishable U (fun _ _ => (0 : ℝ)) hUc
      (Eventually.of_forall fun _ => continuous_const) hDtall
    filter_upwards [hc] with ω hω t
    funext i
    have hz : ∑ j,|X (min t (ρ ω)) ω j-Y (min t (ρ ω)) ω j|=0 := hω t
    have hi : |X (min t (ρ ω)) ω i-Y (min t (ρ ω)) ω i|=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hz i (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  filter_upwards [ae_all_iff.mpr (fun m : ℕ => hcommon (m : ℝ≥0))] with ω hm T t
  let m := ⌈T⌉₊
  have hT : T ≤ (m : ℝ≥0) := Nat.le_ceil T
  have h := hm m (min t T)
  change X (min t (boundedClosedExitTime f T ω)) ω=Y (min t (boundedClosedExitTime f T ω)) ω
  rw [boundedClosedExitTime_prefix f T m hT ω]
  simpa only [min_assoc] using h



end LaguerreGeneral.Internal
