module

public import LaguerreEvolution.Internal.JacobiStoppedL1Bound
public import LaguerreEvolution.Internal.JacobiL1ErrorSmallness
import Mathlib.Tactic

/-! Actual same-driver compatibility through common gap exits, with ONE event
for ALL real horizons and times via countable natural horizons. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_cutoff_common_gap_exit_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∀ᵐ ω ∂P,∀ T t,X (min t (boundedClosedExitTime f T ω)) ω=Y (min t (boundedClosedExitTime f T ω)) ω := by
  dsimp only
  let f := fun t ω => min (jacobiGapSensor d η (X t ω)) (jacobiGapSensor d η (Y t ω))
  let L := 2 * |θ| * (|a+b|+d*(6/δ^2+8/δ^4))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hfa : StronglyAdapted ℱ f := jacobi_common_gap_sensor_stronglyAdapted ℱ d η X Y hXa hYa
  have hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω) :=
    jacobi_common_gap_sensor_continuous_paths d η X Y hXc hYc
  have hcommon (T : ℝ≥0) : ∀ᵐ ω ∂P,∀ t,
      X (min t (boundedClosedExitTime f T ω)) ω=Y (min t (boundedClosedExitTime f T ω)) ω := by
    let ρ := boundedClosedExitTime f T
    let U := fun t ω => ∑ i,|X (min t (ρ ω)) ω i-Y (min t (ρ ω)) ω i|
    have hUi (t : ℝ≥0) : Integrable (U t) P := by
      have hxm := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc d X hXa hXc T t
      have hym := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc d Y hYa hYc T t
      have hm : AEStronglyMeasurable (U t) P := Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        continuous_abs.comp_aestronglyMeasurable
          (((continuous_apply i).comp_aestronglyMeasurable hxm).sub
            ((continuous_apply i).comp_aestronglyMeasurable hym))
      apply (integrable_const (d : ℝ)).mono' hm
      filter_upwards [hX,hY] with ω hx hy
      have hb := unitCube_l1_distance_bound d (X (min t (ρ ω)) ω) (Y (min t (ρ ω)) ω) (hx _) (hy _)
      rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact hb.2
    have hDt (t : ℝ≥0) (ht : t ≤ T) : U t=ᵐ[P] fun _ => (0 : ℝ) := by
      have hn (ω) : 0 ≤ U t ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hz : (∫ ω,U t ω ∂P)=0 := by
        apply le_antisymm ?_ (integral_nonneg hn)
        by_contra hnot
        have hp : 0 < ∫ ω,U t ω ∂P := lt_of_not_ge hnot
        obtain ⟨m,τ,hτ,hsmall⟩ := jacobi_l1_error_two_scale_small d L T
          ((∫ ω,U t ω ∂P)/2) T.coe_nonneg (half_pos hp)
        let A := d/(m+1 : ℝ)+d*(12/(m+1 : ℝ))*T
        have hA : 0 ≤ A := by dsimp only [A]; positivity
        have hs : A*Real.exp (d*L*T) < (∫ ω,U t ω ∂P)/2 := by
          simpa only [A,add_zero,mul_zero,zero_mul] using
            hsmall 0 0 le_rfl le_rfl hτ.le hτ.le
        have hb := jacobi_cutoff_stopped_l1_bound d B hB ℱ hBa hind a b θ δ ε η hδ hε hδη hεη
          X Y hXa hYa hXc hYc hX hY hXI hYI h0 m T t ht
        change (∫ ω,U t ω ∂P) ≤ A*Real.exp (d*L*t) at hb
        have he : Real.exp (d*L*t) ≤ Real.exp (d*L*T) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg d) hL))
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
