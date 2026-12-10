module

public import LaguerreEvolution.Internal.LaguerreUniformDriftL1
public import LaguerreEvolution.Internal.JacobiInteriorCollisionOccupation
import Mathlib.Tactic

/-! Positive collisions are excluded by actual drift Fatou explosion of strict approximants. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerrePositivePairRatio_le_trace (n : ℕ) (z : Fin n → ℝ)
    (hz : ∀ i,0≤z i) (i j : Fin n) (hij : i ≠ j) :
    laguerrePositivePairRatio (z i) (z j) ≤ laguerrePairTrace n z := by
  have hnon (i j) : 0 ≤ laguerrePositivePairRatio (z i) (z j) :=
    laguerrePositivePairRatio_nonneg _ _ (hz i) (hz j)
  have hforward (i j : Fin n) (hij : i < j) :
      laguerrePositivePairRatio (z i) (z j) ≤ laguerrePairTrace n z := by
    unfold laguerrePairTrace
    exact (Finset.single_le_sum (fun k _ => hnon i k)
      (show j ∈ Finset.univ.filter (fun j => i < j) by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact hij)).trans
      (Finset.single_le_sum (f:=fun k => ∑ l ∈ Finset.univ.filter (fun l => k < l),
        laguerrePositivePairRatio (z k) (z l)) (fun k _ => Finset.sum_nonneg fun l _ => hnon k l) (Finset.mem_univ i))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hforward i j h
  · rw [laguerrePositivePairRatio_symm]
    exact hforward j i h

set_option backward.isDefEq.respectTransparency false in
lemma laguerrePairTrace_tendsto_atTop_of_interior_collision (n : ℕ)
    (X : ℕ → Fin n → ℝ) (z : Fin n → ℝ)
    (hXcube : ∀ k i,0≤X k i)
    (hXstrict : ∀ k,Function.Injective (X k))
    (hconv : Tendsto X atTop (𝓝 z)) (i j : Fin n) (hij : i ≠ j)
    (heq : z i=z j) (hz0 : 0 < z i) :
    Tendsto (fun k => laguerrePairTrace n (X k)) atTop atTop := by
  have hi := ((continuous_apply i).tendsto z).comp hconv
  have hj := ((continuous_apply j).tendsto z).comp hconv
  have hnum : Tendsto (fun k => X k i+X k j) atTop (𝓝 (2*z i)) := by
    simpa only [Function.comp_apply,←heq,two_mul] using hi.add hj
  have hden : Tendsto (fun k => |X k i-X k j|) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun k => abs_pos.mpr (sub_ne_zero.mpr ((hXstrict k).ne hij))⟩
    simpa only [Function.comp_apply,← heq,sub_self,abs_zero] using (hi.sub hj).abs
  have hpos : 0 < 2*z i := by positivity
  have hratio : Tendsto (fun k => laguerrePositivePairRatio (X k i) (X k j)) atTop atTop := by
    simpa only [laguerrePositivePairRatio,div_eq_mul_inv,Pi.inv_apply] using
      hnum.pos_mul_atTop hpos hden.inv_tendsto_nhdsGT_zero
  exact tendsto_atTop_mono (fun k => laguerrePositivePairRatio_le_trace n (X k) (hXcube k) i j hij) hratio


lemma laguerrePairTrace_nonneg (n : ℕ) (x : Fin n → ℝ) (hn : ∀i,0≤x i) :
    0≤laguerrePairTrace n x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    laguerrePositivePairRatio_nonneg _ _ (hn i) (hn j)

lemma laguerrePairTrace_le_drift_abs (n : ℕ) (d θ : ℝ) (hd : 0≤d) (hθ : (1/2 : ℝ)≤θ)
    (x : Fin n → ℝ) (hx : StrictMono x) (hn : ∀i,0≤x i) :
    laguerrePairTrace n x≤(n : ℝ)*(∑i,|laguerreItoDrift n d θ x i|) := by
  have hp := le_mul_of_one_le_left (laguerrePairTrace_nonneg n x hn)
    (show 1≤2*θ by linarith)
  have hs := laguerre_positive_pair_trace_le_source_trace n d θ hd (by linarith) x hx hn
  apply hp.trans (hs.trans _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw : jacobiTraceWeight i≤(n : ℝ) := by
    have hi : i.val+1≤n := i.isLt
    dsimp only [jacobiTraceWeight]
    exact_mod_cast hi
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (jacobiTraceWeight_nonneg i)).trans
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _))

lemma laguerre_drift_abs_tendsto_atTop_of_positive_collision (n : ℕ) (d θ : ℝ)
    (hd : 0≤d) (hθ : (1/2 : ℝ)≤θ) (X : ℕ → Fin n → ℝ) (z : Fin n → ℝ)
    (hXn : ∀k i,0≤X k i) (hXs : ∀k,StrictMono (X k))
    (hc : Tendsto X atTop (𝓝 z)) (i j : Fin n) (hij : i≠j)
    (heq : z i=z j) (hz : 0<z i) :
    Tendsto (fun k => ∑i,|laguerreItoDrift n d θ (X k) i|) atTop atTop := by
  have hp := laguerrePairTrace_tendsto_atTop_of_interior_collision n X z hXn
    (fun k => (hXs k).injective) hc i j hij heq hz
  have hn : (0 : ℝ)<n := by
    have hi := i.isLt
    have hnat : 0<n := by omega
    exact_mod_cast hnat
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 hp) ((n : ℝ)*b)] with k hk
  have hh := hk.trans (laguerrePairTrace_le_drift_abs n d θ hd hθ (X k) (hXs k) (hXn k))
  nlinarith only [hh,hn]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_limit_positive_collision_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀i,IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀i,StronglyAdapted ℱ (B i))
    (hind : ∀i s t,s≤t→Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ : ℝ) (hd : 0≤d) (hθ : (1/2 : ℝ)≤θ)
    (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀k,StronglyAdapted ℱ (X k))
    (hXc : ∀k,∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hXn : ∀k,∀ᵐ ω ∂P,∀t i,0≤X k t ω i)
    (hXs : ∀k,∀ᵐ ω ∂P,∀t,StrictMono (X k t ω))
    (hWmart : ∀k i,Martingale (fun t ω => W k t ω i) ℱ P)
    (hWH : ∀k i T,∃H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i)=ᵐ[P]itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀k,∀ᵐ ω ∂P,∀t i,X k t ω i=X k 0 ω i+W k t ω i+
      ∫r in Ioc (0 : ℝ) (t : ℝ),laguerreItoDrift n d θ (X k r.toNNReal ω) i)
    (A : ℝ≥0 → ℝ)
    (hTrace : ∀k T,Integrable (fun ω => laguerreTrace n (X k T ω)) P ∧
      (∫ω,laguerreTrace n (X k T ω) ∂P)≤A T)
    (hconv : ∀ᵐ ω ∂P,∀t,Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),∀i j : Fin n,i≠j→
      ¬(Y r.toNNReal ω i=Y r.toNNReal ω j ∧ 0<Y r.toNNReal ω i) := by
  let H := fun k t ω => ∑i,|laguerreItoDrift n d θ (X k t ω) i|
  let C := fun T : ℝ≥0 => 2*(n : ℝ)*A T+laguerreUniformDriftConstant n d θ*T
  have hm (k t) : AEStronglyMeasurable (H k t) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact continuous_abs.comp_aestronglyMeasurable
      ((laguerreItoDrift_measurable n d θ i).comp_aemeasurable
        ((hXa k t).mono (ℱ.le t)).measurable.aemeasurable).aestronglyMeasurable
  have hc (k) : ∀ᵐ ω ∂P,Continuous (fun t => H k t ω) := by
    filter_upwards [hXc k,hXs k] with ω hxc hxs
    exact continuous_finsetSum _ fun i _ =>
      (laguerreItoDrift_continuous_along n d θ _ hxc (fun t => (hxs t).injective) i).abs
  have hn (k) : ∀ᵐ ω ∂P,∀t,0≤H k t ω := Eventually.of_forall fun ω t =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmean (k i T) : (∫ω,W k T ω i ∂P)=0 :=
    ito_terminal_characterization_zero_mean (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      (fun t ω => laguerreItoDiffusion (X k t ω i)) (fun t ω => W k t ω i) (hWmart k i) (hWH k i) T
  have hb (k) (T : ℝ≥0) : Integrable (fun ω => ∫r in Ioc (0 : ℝ) (T : ℝ),H k r.toNNReal ω) P ∧
      (∫ω,(∫r in Ioc (0 : ℝ) (T : ℝ),H k r.toNNReal ω) ∂P)≤C T := by
    obtain ⟨hi,hh⟩ := laguerre_source_uniform_drift_L1 P n d θ hd (by linarith) (X k) (W k)
      (fun t => ((hXa k t).mono (ℱ.le t)).aestronglyMeasurable) (hXc k) (hXn k) (hXs k)
      (fun i t => (hWmart k i).integrable t) (hmean k) (hEq k) T (hTrace k T).1
    refine ⟨hi,hh.trans ?_⟩
    change 2*(n : ℝ)*(∫ ω, laguerreTrace n (X k T ω) ∂P)+_ ≤
      2*(n : ℝ)*A T+_
    exact add_le_add (mul_le_mul_of_nonneg_left (hTrace k T).2 (by positivity : 0 ≤ 2*(n : ℝ))) le_rfl
  have hno (m : ℕ) : ∀ᵐ ω ∂P,∀ᵐ r : ℝ,
      ¬Tendsto (fun k => horizonIntegrand (H k) (m : ℝ≥0) (r,ω)) atTop atTop := by
    have hp (k) := continuous_nonnegative_horizon_integrable_prod P (H k) (hm k) (hc k) (hn k) (m : ℝ≥0) (hb k m).1
    have hpnon (k) : ∀ᵐ z ∂volume.prod P,0≤horizonIntegrand (H k) (m : ℝ≥0) z := by
      apply Eventually.of_forall
      intro z
      by_cases hw : z∈itoTimeWindow (m : ℝ≥0)
      · simpa only [horizonIntegrand,indicator_of_mem hw] using Finset.sum_nonneg
          (s:=Finset.univ) (fun i _ => abs_nonneg (laguerreItoDrift n d θ (X k z.1.toNNReal z.2) i))
      · simp only [horizonIntegrand,indicator_of_notMem hw,le_refl]
    have hf := ae_not_tendsto_atTop_of_uniform_integral_bound (volume.prod P)
      (fun k => horizonIntegrand (H k) (m : ℝ≥0)) (fun k => (hp k).1) hpnon (C m)
      (fun k => (hp k).2.trans_le (hb k m).2)
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ:=P) (ν:=volume)).quasiMeasurePreserving.ae hf)
  filter_upwards [ae_all_iff.mpr hno,hconv,ae_all_iff.mpr hXn,ae_all_iff.mpr hXs] with ω hnoω hcv hx hnω
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hnoω),ae_restrict_mem measurableSet_Ioi] with r hr hrpos
  intro i j hij hbad
  obtain ⟨m,hmr⟩ := exists_nat_gt r.toNNReal
  have hrm : r≤(m : ℝ) := (Real.le_coe_toNNReal r).trans (by exact_mod_cast hmr.le)
  have hexplode := laguerre_drift_abs_tendsto_atTop_of_positive_collision n d θ hd hθ
    (fun k => X k r.toNNReal ω) (Y r.toNNReal ω) (fun k => hx k _) (fun k => hnω k _)
    (hcv _) i j hij hbad.1 hbad.2
  apply hr m
  convert hexplode using 1
  funext k
  have hw : (r,ω)∈itoTimeWindow (m : ℝ≥0) := ⟨hrpos,by simpa only [NNReal.coe_natCast] using hrm⟩
  simp only [horizonIntegrand,indicator_of_mem hw,H]

end LaguerreGeneral.Internal
