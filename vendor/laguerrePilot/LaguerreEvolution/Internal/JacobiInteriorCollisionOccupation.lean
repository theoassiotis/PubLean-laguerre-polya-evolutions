module

public import LaguerreEvolution.Internal.FatouNonexplosion
public import LaguerreEvolution.Internal.JacobiUniformDriftL1
public import LaguerreEvolution.Internal.WeakStartJacobiPathLimit
import Mathlib.Tactic

/-! Actual nonnegative pair-trace bounds exclude interior collision occupation. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobiPositivePairRatio_le_trace (n : ℕ) (z : Fin n → ℝ)
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1) (i j : Fin n) (hij : i ≠ j) :
    jacobiPositivePairRatio (z i) (z j) ≤ jacobiPairTrace n z := by
  have hnon (i j) : 0 ≤ jacobiPositivePairRatio (z i) (z j) :=
    jacobiPositivePairRatio_nonneg _ _ ⟨hz.1 i,hz.2 i⟩ ⟨hz.1 j,hz.2 j⟩
  have hforward (i j : Fin n) (hij : i < j) :
      jacobiPositivePairRatio (z i) (z j) ≤ jacobiPairTrace n z := by
    unfold jacobiPairTrace
    exact (Finset.single_le_sum (fun k _ => hnon i k)
      (show j ∈ Finset.univ.filter (fun j => i < j) by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact hij)).trans
      (Finset.single_le_sum (f:=fun k => ∑ l ∈ Finset.univ.filter (fun l => k < l),
        jacobiPositivePairRatio (z k) (z l)) (fun k _ => Finset.sum_nonneg fun l _ => hnon k l) (Finset.mem_univ i))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hforward i j h
  · rw [jacobiPositivePairRatio_symm]
    exact hforward j i h

set_option backward.isDefEq.respectTransparency false in
lemma jacobiPairTrace_tendsto_atTop_of_interior_collision (n : ℕ)
    (X : ℕ → Fin n → ℝ) (z : Fin n → ℝ)
    (hXcube : ∀ k,X k ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ k,Function.Injective (X k))
    (hconv : Tendsto X atTop (𝓝 z)) (i j : Fin n) (hij : i ≠ j)
    (heq : z i=z j) (hz0 : 0 < z i) (hz1 : z i < 1) :
    Tendsto (fun k => jacobiPairTrace n (X k)) atTop atTop := by
  have hi := ((continuous_apply i).tendsto z).comp hconv
  have hj := ((continuous_apply j).tendsto z).comp hconv
  have hnum : Tendsto (fun k => X k i*(1-X k i)+X k j*(1-X k j)) atTop
      (𝓝 (2*(z i*(1-z i)))) := by
    simpa only [Function.comp_apply,← heq,two_mul] using (hi.mul (tendsto_const_nhds.sub hi)).add
      (hj.mul (tendsto_const_nhds.sub hj))
  have hden : Tendsto (fun k => |X k i-X k j|) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun k => abs_pos.mpr (sub_ne_zero.mpr ((hXstrict k).ne hij))⟩
    simpa only [Function.comp_apply,← heq,sub_self,abs_zero] using (hi.sub hj).abs
  have hpos : 0 < 2*(z i*(1-z i)) := by positivity
  have hratio : Tendsto (fun k => jacobiPositivePairRatio (X k i) (X k j)) atTop atTop := by
    simpa only [jacobiPositivePairRatio,div_eq_mul_inv,Pi.inv_apply] using
      hnum.pos_mul_atTop hpos hden.inv_tendsto_nhdsGT_zero
  exact tendsto_atTop_mono (fun k => jacobiPositivePairRatio_le_trace n (X k) (hXcube k) i j hij) hratio

set_option backward.isDefEq.respectTransparency false in
lemma continuous_nonnegative_horizon_integrable_prod
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hHm : ∀ t,AEStronglyMeasurable (H t) P)
    (hHc : ∀ᵐ ω ∂P,Continuous (fun t => H t ω))
    (hHn : ∀ᵐ ω ∂P,∀ t,0 ≤ H t ω) (T : ℝ≥0)
    (hInt : Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),H r.toNNReal ω) P) :
    Integrable (horizonIntegrand H T) (volume.prod P) ∧
      (∫ z,horizonIntegrand H T z ∂volume.prod P)=
        ∫ ω,(∫ r in Ioc (0 : ℝ) (T : ℝ),H r.toNNReal ω) ∂P := by
  have hm := continuous_process_horizon_aestronglyMeasurable P H hHm hHc T
  have hfiber : ∀ᵐ ω ∂P,Integrable (fun r : ℝ => horizonIntegrand H T (r,ω)) volume := by
    filter_upwards [hHc] with ω hc
    have hi : IntegrableOn (fun r : ℝ => H r.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hc.comp continuous_real_toNNReal).intervalIntegrable 0 T)
    have hh := (integrable_indicator_iff measurableSet_Ioc).mpr hi
    have heq : (fun r : ℝ => horizonIntegrand H T (r,ω)) =
        (Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => H r.toNNReal ω) := by
      funext r
      by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
      · simp [horizonIntegrand,itoTimeWindow,hr]
      · simp [horizonIntegrand,itoTimeWindow,hr]
    rw [heq]
    exact hh
  have hnorm : (fun ω => ∫ r : ℝ,‖horizonIntegrand H T (r,ω)‖)=ᵐ[P]
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),H r.toNNReal ω) := by
    filter_upwards [hHn] with ω hn
    calc
      _ = ∫ r : ℝ,(Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => H r.toNNReal ω) r := by
        apply integral_congr_ae
        exact Eventually.of_forall fun r => by
          by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
          · simp [horizonIntegrand,itoTimeWindow,hr,Real.norm_eq_abs,abs_of_nonneg (hn r.toNNReal)]
          · simp [horizonIntegrand,itoTimeWindow,hr]
      _ = _ := integral_indicator measurableSet_Ioc
  have hi := (integrable_prod_iff' hm).mpr ⟨hfiber,hInt.congr hnorm.symm⟩
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change (∫ r : ℝ,(Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => H r.toNNReal ω) r) = _
    exact integral_indicator measurableSet_Ioc

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_interior_collision_occupation_of_pair_integral_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ k t,AEStronglyMeasurable (X k t) P)
    (hXc : ∀ k,∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hXcube : ∀ k,∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ k,∀ᵐ ω ∂P,∀ t,StrictMono (X k t ω))
    (hconv : ∀ᵐ ω ∂P,∀ t,Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (C : ℝ≥0 → ℝ)
    (hpair : ∀ k (T : ℝ≥0),Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),jacobiPairTrace n (X k r.toNNReal ω)) P ∧
      (∫ ω,(∫ r in Ioc (0 : ℝ) (T : ℝ),jacobiPairTrace n (X k r.toNNReal ω)) ∂P) ≤ C T) :
    ∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),∀ i j : Fin n,i ≠ j →
      ¬(Y r.toNNReal ω i=Y r.toNNReal ω j ∧ 0 < Y r.toNNReal ω i ∧ Y r.toNNReal ω i < 1) := by
  let H := fun k t ω => jacobiPairTrace n (X k t ω)
  have hHm (k t) : AEStronglyMeasurable (H k t) P :=
    ((jacobiPairTrace_measurable n).comp_aemeasurable (hXm k t).aemeasurable).aestronglyMeasurable
  have hHc (k) : ∀ᵐ ω ∂P,Continuous (fun t => H k t ω) := by
    filter_upwards [hXc k,hXstrict k] with ω hc hs
    exact jacobiPairTrace_continuous_along n _ hc (fun t => (hs t).injective)
  have hHn (k) : ∀ᵐ ω ∂P,∀ t,0 ≤ H k t ω :=
    (hXcube k).mono fun _ hc t => jacobiPairTrace_nonneg n _ (hc t)
  have hno (m : ℕ) : ∀ᵐ ω ∂P,∀ᵐ r : ℝ,
      ¬Tendsto (fun k => horizonIntegrand (H k) (m : ℝ≥0) (r,ω)) atTop atTop := by
    have hprod (k) := continuous_nonnegative_horizon_integrable_prod P (H k) (hHm k) (hHc k)
      (hHn k) (m : ℝ≥0) (hpair k m).1
    have hn (k) : ∀ᵐ z ∂volume.prod P,0 ≤ horizonIntegrand (H k) (m : ℝ≥0) z := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=P)).ae (hHn k)] with z hz
      by_cases hw : z ∈ itoTimeWindow (m : ℝ≥0)
      · simpa only [horizonIntegrand,indicator_of_mem hw] using hz z.1.toNNReal
      · simp only [horizonIntegrand,indicator_of_notMem hw,le_refl]
    have hf := ae_not_tendsto_atTop_of_uniform_integral_bound (volume.prod P)
      (fun k => horizonIntegrand (H k) (m : ℝ≥0)) (fun k => (hprod k).1) hn (C m)
      (fun k => (hprod k).2.trans_le (hpair k m).2)
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ:=P) (ν:=volume)).quasiMeasurePreserving.ae hf)
  filter_upwards [ae_all_iff.mpr hno,hconv,ae_all_iff.mpr hXcube,ae_all_iff.mpr hXstrict] with
    ω hn hc hcube hs
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hn),ae_restrict_mem measurableSet_Ioi] with r hr hrpos
  intro i j hij hbad
  obtain ⟨m,hm⟩ := exists_nat_gt r.toNNReal
  have hrm : r ≤ (m : ℝ) := (Real.le_coe_toNNReal r).trans (by exact_mod_cast hm.le)
  have hexplode := jacobiPairTrace_tendsto_atTop_of_interior_collision n
    (fun k => X k r.toNNReal ω) (Y r.toNNReal ω)
    (fun k => hcube k _) (fun k => (hs k _).injective) (hc _) i j hij hbad.1 hbad.2.1 hbad.2.2
  apply hr m
  convert hexplode using 1
  funext k
  have hw : (r,ω) ∈ itoTimeWindow (m : ℝ≥0) := ⟨hrpos,by simpa only [NNReal.coe_natCast] using hrm⟩
  simp only [horizonIntegrand,indicator_of_mem hw,H]

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_limit_interior_collision_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i,StronglyAdapted ℱ (B i))
    (hind : ∀ i s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (hθ : (1/2 : ℝ) ≤ θ)
    (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k,StronglyAdapted ℱ (X k))
    (hXc : ∀ k,∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hXcube : ∀ k,∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ k,∀ᵐ ω ∂P,∀ t,StrictMono (X k t ω))
    (hWmart : ∀ k i,Martingale (fun t ω => W k t ω i) ℱ P)
    (hWH : ∀ k i T,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ k,∀ᵐ ω ∂P,∀ t i,X k t ω i=X k 0 ω i+W k t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)
    (hconv : ∀ᵐ ω ∂P,∀ t,Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),∀ i j : Fin n,i ≠ j →
      ¬(Y r.toNNReal ω i=Y r.toNNReal ω j ∧ 0 < Y r.toNNReal ω i ∧ Y r.toNNReal ω i < 1) := by
  let C := fun (T : ℝ≥0) => (n : ℝ)*(2*(∑ i : Fin n,jacobiTraceWeight i)+
      jacobiUniformDriftConstant n a b θ*T)+
    (2*θ*(∑ i : Fin n,jacobiTraceWeight i)*(|a|+|a+b|+n))*T
  have hmean (k i T) : (∫ ω,W k T ω i ∂P)=0 :=
    ito_terminal_characterization_zero_mean (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      (fun t ω => jacobiItoDiffusion (X k t ω i)) (fun t ω => W k t ω i)
      (hWmart k i) (hWH k i) T
  exact jacobi_interior_collision_occupation_of_pair_integral_bound P n X Y
    (fun k t => ((hXa k t).mono (ℱ.le t)).aestronglyMeasurable) hXc hXcube hXstrict hconv C
    (fun k T => jacobi_source_uniform_pair_L1 P n a b θ hθ (X k) (W k)
      (fun t => ((hXa k t).mono (ℱ.le t)).aestronglyMeasurable) (hXc k) (hXcube k) (hXstrict k)
      (fun i t => (hWmart k i).integrable t) (hmean k) (hEq k) T)

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_jacobi_interior_collision_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    ∃ X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ, (∀ k : ℕ,
      StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (X k) t ω)) ∧ ((X k) 0=ᵐ[P] (fun _ω : Ω => jacobiStrictInitialState n x k)) ∧
      (∀ᵐ ω ∂P,∀ t,(X k) t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧ StrictMono ((X k) t ω)) ∧
      StronglyAdapted ℱ (W k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (W k) t ω)) ∧
      (∀ i,Martingale (fun t ω => (W k) t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => (W k) t ω i) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
          (fun ω => (W k) S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P,∀ S i,(X k) S ω i=(fun _ω : Ω => jacobiStrictInitialState n x k) ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)+(W k) S ω i) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
        (fun ω => (X k) S ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ) ∧
      ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
        Y = vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧
        (Y 0 =ᵐ[P] fun _ω : Ω => x.val) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
          Y t ω ∈ orderedUnitCube n ∧ Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        (∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
          ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k) ∧
    ∃ J : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
      (∀ i,Martingale (fun t ω => J t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ T,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) T ∧
          (fun ω => J T ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ T,(∫ ω,J T ω i ∂P)=0) ∧ ∀ T,(∫ ω,J T ω i^2 ∂P) ≤ T) ∧
      (∀ i T,
        Tendsto (fun k => ∫ ω,(W k T ω i-J T ω i)^2 ∂P) atTop (𝓝 0) ∧
        TendstoInMeasure P (fun k ω => W k T ω i) atTop (fun ω => J T ω i) ) ∧
      ∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),∀ i j : Fin n,i ≠ j →
        ¬(Y r.toNNReal ω i=Y r.toNNReal ω j ∧ 0 < Y r.toNNReal ω i ∧ Y r.toNNReal ω i < 1) := by
  obtain ⟨X,W,hsol,Y,hYdef,hYa,hY0,hcommon,hinc,J,hJa,hJc,hJcoord,hJlim⟩ :=
    exists_weak_start_jacobi_path_limit_with_noise
      n B hB ℱ hBa hind hcross hjoint a b θ ha hb hθ x
  have hWmart (k i) : Martingale (fun t ω => W k t ω i) ℱ P :=
    ((hsol k).2.2.2.2.2.2.1 i).1
  have hWH (k i T) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H :=
    ((hsol k).2.2.2.2.2.2.1 i).2.2 T
  have hEq (k) : ∀ᵐ ω ∂P,∀ t i,X k t ω i=X k 0 ω i+W k t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i := by
    rcases hsol k with ⟨_hXa,_hXc,h0,_hcube,_hWa,_hWc,_hWcoord,_hXd,hrec,_hXI⟩
    filter_upwards [h0,hrec] with ω hz hr t i
    have hi := hr t i
    rw [hz]
    linarith only [hi]
  have hno := jacobi_source_limit_interior_collision_occupation_zero n B hB ℱ hBa hind a b θ hθ X W Y
    (fun k => (hsol k).1) (fun k => (hsol k).2.1)
    (fun k => (hsol k).2.2.2.1.mono fun _ h t => (h t).1)
    (fun k => (hsol k).2.2.2.1.mono fun _ h t => (h t).2)
    hWmart hWH hEq (hcommon.mono fun _ h t => (h.2 t).2)
  exact ⟨X,W,hsol,Y,hYdef,hYa,hY0,hcommon,hinc,J,hJa,hJc,hJcoord,hJlim,hno⟩

end LaguerreGeneral.Internal
