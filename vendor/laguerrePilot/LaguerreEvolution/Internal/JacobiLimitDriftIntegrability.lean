module

public import LaguerreEvolution.Internal.JacobiInteriorCollisionOccupation
import Mathlib.Tactic

/-! Literal source drift L¹ at time zero, produced by Fatou from actual source families. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma nonnegative_ae_limit_integrable_of_uniform_integral_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ) (f : α → ℝ)
    (hFi : ∀ k,Integrable (F k) μ) (hFn : ∀ k,∀ᵐ z ∂μ,0 ≤ F k z)
    (hfn : ∀ᵐ z ∂μ,0 ≤ f z)
    (hconv : ∀ᵐ z ∂μ,Tendsto (fun k => F k z) atTop (𝓝 (f z)))
    (C : ℝ) (hbound : ∀ k,(∫ z,F k z ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ z,f z ∂μ) ≤ C := by
  let G := fun k z => ENNReal.ofReal (F k z)
  have hGm (k) : AEMeasurable (G k) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hFi k).aestronglyMeasurable.aemeasurable
  have hGi (k) : (∫⁻ z,G k z ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi k) (hFn k)]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hfatou : (∫⁻ z,ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ z,liminf (fun k => G k z) atTop ∂μ := lintegral_congr_ae (by
        filter_upwards [hconv] with z hz
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm)
      _ ≤ _ := (lintegral_liminf_le' hGm).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hGi))
  have hfi : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hFi k).aestronglyMeasurable) hconv,
      (hasFiniteIntegral_iff_ofReal hfn).mpr (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfn] at hfatou
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hFn 0)).trans (hbound 0)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hfn),ENNReal.toReal_ofReal hC] using h

set_option backward.isDefEq.respectTransparency false in
lemma jacobiItoDrift_tendsto_at_injective (n : ℕ) (a b θ : ℝ)
    (X : ℕ → Fin n → ℝ) (z : Fin n → ℝ)
    (hconv : Tendsto X atTop (𝓝 z)) (hz : Function.Injective z) (i : Fin n) :
    Tendsto (fun k => jacobiItoDrift n a b θ (X k) i) atTop
      (𝓝 (jacobiItoDrift n a b θ z i)) := by
  have hc (j) : Tendsto (fun k => X k j) atTop (𝓝 (z j)) := (tendsto_pi_nhds.mp hconv) j
  unfold jacobiItoDrift
  apply tendsto_const_nhds.mul
  apply (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hc i))).add
  apply tendsto_finsetSum
  intro j hj
  exact ((tendsto_const_nhds.mul (hc i)).mul (tendsto_const_nhds.sub (hc i))).div
    ((hc i).sub (hc j)) (sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hj).1.symm))

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_limit_drift_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i,StronglyAdapted ℱ (B i))
    (hind : ∀ i s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (hθ : 0 ≤ θ)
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
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hYs : ∀ᵐ ω ∂P,∀ t : ℝ≥0,0 < t → Function.Injective (Y t ω))
    (hconv : ∀ᵐ ω ∂P,∀ t,Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) :
    (∀ T : ℝ≥0,
      Integrable (horizonIntegrand
        (fun t ω => ∑ i,|jacobiItoDrift n a b θ (Y t ω) i|) T) (volume.prod P) ∧
      (∫ z,horizonIntegrand (fun t ω => ∑ i,|jacobiItoDrift n a b θ (Y t ω) i|) T z ∂volume.prod P) ≤
        2*(∑ i : Fin n,jacobiTraceWeight i)+jacobiUniformDriftConstant n a b θ*T) ∧
    ∀ᵐ ω ∂P,∀ S : ℝ≥0,∀ i : Fin n,IntegrableOn
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) (Ioc (0 : ℝ) (S : ℝ)) := by
  let H := fun k t ω => ∑ i,|jacobiItoDrift n a b θ (X k t ω) i|
  let L := fun t ω => ∑ i,|jacobiItoDrift n a b θ (Y t ω) i|
  let C := fun (T : ℝ≥0) => 2*(∑ i : Fin n,jacobiTraceWeight i)+jacobiUniformDriftConstant n a b θ*T
  have hmean (k i T) : (∫ ω,W k T ω i ∂P)=0 :=
    ito_terminal_characterization_zero_mean (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      (fun t ω => jacobiItoDiffusion (X k t ω i)) (fun t ω => W k t ω i)
      (hWmart k i) (hWH k i) T
  have hHm (k t) : AEStronglyMeasurable (H k t) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact continuous_abs.comp_aestronglyMeasurable
      ((jacobiItoDrift_measurable n a b θ i).comp_aemeasurable
        ((hXa k t).mono (ℱ.le t)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hHc (k) : ∀ᵐ ω ∂P,Continuous (fun t => H k t ω) := by
    filter_upwards [hXc k,hXstrict k] with ω hc hs
    exact continuous_finsetSum _ fun i _ =>
      (jacobiItoDrift_continuous_along n a b θ _ hc (fun t => (hs t).injective) i).abs
  have hLn : ∀ t ω,0 ≤ L t ω := fun t ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFn (T : ℝ≥0) (k) : ∀ᵐ z ∂volume.prod P,0 ≤ horizonIntegrand (H k) T z :=
    Eventually.of_forall fun z => by
      by_cases hw : z ∈ itoTimeWindow T
      · simp only [horizonIntegrand,indicator_of_mem hw,H]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · simp only [horizonIntegrand,indicator_of_notMem hw,le_refl]
  have hfn (T : ℝ≥0) : ∀ᵐ z ∂volume.prod P,0 ≤ horizonIntegrand L T z :=
    Eventually.of_forall fun z => by
      by_cases hw : z ∈ itoTimeWindow T
      · simpa only [horizonIntegrand,indicator_of_mem hw] using hLn z.1.toNNReal z.2
      · simp only [horizonIntegrand,indicator_of_notMem hw,le_refl]
  have hprod (T : ℝ≥0) : Integrable (horizonIntegrand L T) (volume.prod P) ∧
      (∫ z,horizonIntegrand L T z ∂volume.prod P) ≤ C T := by
    have hbound (k) := jacobi_source_uniform_drift_L1 P n a b θ hθ (X k) (W k)
      (fun t => ((hXa k t).mono (ℱ.le t)).aestronglyMeasurable) (hXc k) (hXcube k) (hXstrict k)
      (fun i t => (hWmart k i).integrable t) (hmean k) (hEq k) T
    have hPi (k) := continuous_nonnegative_horizon_integrable_prod P (H k) (hHm k) (hHc k)
      (Eventually.of_forall fun ω t => Finset.sum_nonneg fun _ _ => abs_nonneg _) T (hbound k).1
    have hlim : ∀ᵐ z ∂volume.prod P,Tendsto (fun k => horizonIntegrand (H k) T z) atTop
        (𝓝 (horizonIntegrand L T z)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=P)).ae hconv,
        (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=P)).ae hYs] with z hc hs
      by_cases hw : z ∈ itoTimeWindow T
      · simp only [horizonIntegrand,indicator_of_mem hw]
        exact tendsto_finsetSum _ fun i _ =>
          (jacobiItoDrift_tendsto_at_injective n a b θ _ _ (hc _) (hs _ (Real.toNNReal_pos.mpr hw.1)) i).abs
      · simp only [horizonIntegrand,indicator_of_notMem hw]
        exact tendsto_const_nhds
    exact nonnegative_ae_limit_integrable_of_uniform_integral_bound (volume.prod P)
      (fun k => horizonIntegrand (H k) T) (horizonIntegrand L T) (fun k => (hPi k).1)
      (hFn T) (hfn T) hlim (C T) (fun k => (hPi k).2.trans_le (hbound k).2)
  refine ⟨hprod,?_⟩
  have hpath (m : ℕ) : ∀ᵐ ω ∂P,IntegrableOn (fun r : ℝ => L r.toNNReal ω) (Ioc (0 : ℝ) (m : ℝ)) := by
    have hi := (hprod (m : ℝ≥0)).1.prod_left_ae
    filter_upwards [hi] with ω hω
    have heq : (fun r : ℝ => horizonIntegrand L (m : ℝ≥0) (r,ω)) =
        (Ioc (0 : ℝ) (m : ℝ)).indicator (fun r => L r.toNNReal ω) := by
      funext r
      by_cases hr : r ∈ Ioc (0 : ℝ) (m : ℝ)
      · simp [horizonIntegrand,itoTimeWindow,hr]
      · simp [horizonIntegrand,itoTimeWindow,hr]
    rw [heq] at hω
    exact (integrable_indicator_iff measurableSet_Ioc).mp hω
  filter_upwards [ae_all_iff.mpr hpath,hYc] with ω hp hc
  intro S i
  obtain ⟨m,hm⟩ := exists_nat_gt S
  have hbm : AEStronglyMeasurable (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i)
      (volume.restrict (Ioc (0 : ℝ) (m : ℝ))) :=
    ((jacobiItoDrift_measurable n a b θ i).comp (hc.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
  have hbi : IntegrableOn (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i)
      (Ioc (0 : ℝ) (m : ℝ)) := (hp m).mono' hbm (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun j _ => abs_nonneg (jacobiItoDrift n a b θ (Y r.toNNReal ω) j)) (Finset.mem_univ i))
  exact hbi.mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hm.le))

end LaguerreGeneral.Internal
