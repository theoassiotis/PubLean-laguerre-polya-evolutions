module

public import LaguerreEvolution.Internal.VectorL1Expectation
public import LaguerreEvolution.Internal.HorizonMartingaleMaximal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic

/-! Integrable finite-horizon envelopes, continuous expectations and genuine
expectation/time interchange for continuous finite-vector SDE comparisons. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma process_expectation_continuous_of_horizon_envelopes
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : ℝ≥0 → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (H t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (hG : ∀ T : ℝ≥0, ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖H t ω‖ ≤ G ω) :
    (∀ t, Integrable (H t) P) ∧ Continuous (fun t => ∫ ω, H t ω ∂P) := by
  constructor
  · intro t
    obtain ⟨G, hGi, hb⟩ := hG t
    exact hGi.mono' (hm t) (hb.mono fun _ h => h t le_rfl)
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨G, hGi, hb⟩ := hG (t + 1)
    apply continuousAt_of_dominated (Eventually.of_forall hm) _ hGi
      (hc.mono fun _ h => h.continuousAt)
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
    exact hb.mono fun _ h => h s hs.le

lemma integrable_envelope_process_time_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : ℝ≥0 → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (H t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (G : Ω → ℝ) (hGi : Integrable G P)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ G ω) (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) ∂P) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, H r.toNNReal ω ∂P) := by
  have hi (t) : Integrable (H t) P := hGi.mono' (hm t) (hb.mono fun _ h => h t)
  have hSm (n : ℕ) : AEStronglyMeasurable (uniformTimeWeightSum H T n) P :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hm _).mul_const _)
  have hlim := uniformTimeWeightSum_tendsto_ae H T hc
  have hDm : AEStronglyMeasurable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hSm hlim
  have hDb : ∀ᵐ ω ∂P, ‖∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω‖ ≤ G ω * (T : ℝ) := by
    filter_upwards [hb] with ω hω
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (T : ℝ)) measure_Ioc_lt_top (fun r _ => hω r.toNNReal)
    simpa only [Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, mul_comm] using h
  have hsumBound (n) : ∀ᵐ ω ∂P, ‖uniformTimeWeightSum H T n ω‖ ≤ G ω * (T : ℝ) := by
    filter_upwards [hb] with ω hω
    have hg : 0 ≤ G ω := (norm_nonneg (H 0 ω)).trans (hω 0)
    simpa only [Real.coe_toNNReal _ hg] using uniformTimeWeightSum_norm_le H T
      (Real.toNNReal (G ω)) ω (fun t => by simpa only [Real.coe_toNNReal _ hg] using hω t) n
  refine ⟨(hGi.mul_const (T : ℝ)).mono' hDm hDb, ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence (fun ω => G ω * (T : ℝ))
    hSm (hGi.mul_const _) hsumBound hlim
  let M : ℝ≥0 → Unit → ℝ := fun t _ => ∫ ω, H t ω ∂P
  have hMc : Continuous (fun t => M t ()) := continuous_of_dominated hm
    (fun t => hb.mono fun _ h => h t) hGi hc
  have hmean := uniformTimeWeightSum_tendsto M T () hMc
  have heq (n : ℕ) : (∫ ω, uniformTimeWeightSum H T n ω ∂P) = uniformTimeWeightSum M T n () := by
    change (∫ ω, ∑ i ∈ Finset.range (n + 1), H (uniformItoTime T n i) ω *
      ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) ∂P) = _
    rw [integral_finsetSum _ (fun i _ => (hi _).mul_const _)]
    simp only [integral_mul_const, uniformTimeWeightSum, M]
  simp only [heq] at hconv
  exact tendsto_nhds_unique hconv hmean

lemma vector_l1_expectation_of_horizon_envelopes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hG : ∀ T : ℝ≥0, ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∑ i, |X t ω i - Y t ω i|) ≤ G ω) :
    (∀ t, Integrable (fun ω => ∑ i, |X t ω i - Y t ω i|) P) ∧
    Continuous (fun t => ∫ ω, ∑ i, |X t ω i - Y t ω i| ∂P) ∧
    ∀ T : ℝ≥0,
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) ∂P) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i| ∂P) := by
  let U := fun t ω => ∑ i, |X t ω i - Y t ω i|
  have hUa := vector_l1_distance_stronglyAdapted ℱ n X Y hXa hYa
  have hUc := vector_l1_distance_continuous_paths P n X Y hXc hYc
  have hUm (t) : AEStronglyMeasurable (U t) P := ((hUa t).mono (ℱ.le t)).aestronglyMeasurable
  have hUn (t ω) : 0 ≤ U t ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hGnorm : ∀ T : ℝ≥0, ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖U t ω‖ ≤ G ω := by
    intro T
    obtain ⟨G, hGi, hb⟩ := hG T
    refine ⟨G, hGi, hb.mono fun ω h t ht => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hUn t ω)]
    exact h t ht
  obtain ⟨hi, hc⟩ := process_expectation_continuous_of_horizon_envelopes U hUm hUc hGnorm
  refine ⟨hi, hc, ?_⟩
  intro T
  obtain ⟨G, hGi, hb⟩ := hGnorm T
  let V := fun t ω => U (min t T) ω
  have hVm (t) : AEStronglyMeasurable (V t) P := hUm _
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    hUc.mono fun _ h => h.comp (continuous_id.min continuous_const)
  have hVb : ∀ᵐ ω ∂P, ∀ t, ‖V t ω‖ ≤ G ω :=
    hb.mono fun _ h t => h _ (min_le_right _ _)
  have htime := integrable_envelope_process_time_expectation V hVm hVc G hGi hVb T
  have heq (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) : V r.toNNReal = U r.toNNReal := by
    dsimp only [V]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hinner (ω) : (∫ r in Ioc (0 : ℝ) (T : ℝ), V r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), U r.toNNReal ω :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => congrFun (heq r hr) ω
  rw [show (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), V r.toNNReal ω) =
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), U r.toNNReal ω) from funext hinner] at htime
  refine ⟨htime.1, htime.2.trans ?_⟩
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => congrArg (fun f => ∫ ω, f ω ∂P) (heq r hr)

lemma real_martingale_square_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P) :
    Submartingale (fun t ω => M t ω ^ 2) ℱ P := by
  refine ⟨fun t => (hM.stronglyMeasurable t).pow 2, ?_, fun t => (hM2 t).integrable_sq⟩
  intro s t hst
  have hi : Integrable (fun ω => ‖M t ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using (hM2 t).integrable_sq
  have hc := Integrable.norm_condExp_rpow_le (m := ℱ s) (by norm_num : (1 : ℝ) ≤ 2) hi
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hc
  filter_upwards [hc, hM.condExp_ae_eq hst] with ω hω he
  simpa only [he] using hω

lemma finite_nonnegative_submartingale_maximal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ) (hZ : Submartingale Z ℱ P)
    (hZn : ∀ t ω, 0 ≤ Z t ω) (s : Finset ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t ∈ s, (ε : ℝ) ≤ Z t ω} ≤
      ENNReal.ofReal (∫ ω, Z (s.sup id) ω ∂P) := by
  classical
  let u := sortedItoTime s
  let 𝒢 := sampledItoFiltration ℱ u (sortedItoTime_mono s)
  have hsub : Submartingale (fun n ω => Z (u n) ω) 𝒢 P :=
    ⟨fun n => hZ.stronglyMeasurable (u n),
      fun i j hij => hZ.2.1 _ _ (sortedItoTime_mono s hij), fun n => hZ.integrable (u n)⟩
  have hmax := maximal_ineq hsub (fun n ω => hZn (u n) ω) (ε := ε) s.card
  have hsubset : {ω | ∃ t ∈ s, (ε : ℝ) ≤ Z t ω} ⊆
      {ω | (ε : ℝ) ≤ (Finset.range (s.card + 1)).sup' Finset.nonempty_range_add_one
        (fun k => Z (u k) ω)} := by
    rintro ω ⟨t, ht, hε⟩
    obtain ⟨k, hk, hkt⟩ := sortedItoTime_mem s ht
    apply hε.trans
    rw [← hkt]
    exact Finset.le_sup' (fun k => Z (u k) ω) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
  calc
    _ ≤ (ε : ℝ≥0∞) * P {ω | (ε : ℝ) ≤
        (Finset.range (s.card + 1)).sup' Finset.nonempty_range_add_one (fun k => Z (u k) ω)} := by gcongr
    _ ≤ _ := hmax.trans (ENNReal.ofReal_le_ofReal (by
      have hu : u s.card = s.sup id := by simp only [u, sortedItoTime, lt_self_iff_false, dite_false]
      rw [hu]
      exact setIntegral_le_integral (hZ.integrable (s.sup id)) (Eventually.of_forall (hZn _))))

lemma countable_nonnegative_submartingale_maximal_on_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Submartingale M ℱ P) (hMn : ∀ t ω, 0 ≤ M t ω) (T : ℝ≥0) (R : ℝ)
    (hR : ∀ t ≤ T, (∫ ω, M t ω ∂P) ≤ R)
    (u : ℕ → ℝ≥0) (hu : ∀ n, u n ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ M (u n) ω} ≤ ENNReal.ofReal R := by
  classical
  let A := fun N : ℕ => {ω | ∃ n ≤ N, (ε : ℝ) ≤ M (u n) ω}
  have hmono : Monotone A := by
    intro N K hNK ω
    rintro ⟨n, hn, hε⟩
    exact ⟨n, hn.trans hNK, hε⟩
  have heq : {ω | ∃ n, (ε : ℝ) ≤ M (u n) ω} = ⋃ N, A N := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, A]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, n, le_rfl, hn⟩
    · rintro ⟨N, n, _, hn⟩; exact ⟨n, hn⟩
  rw [heq, hmono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  have hset : A N = {ω | ∃ t ∈ (Finset.range (N + 1)).image u, (ε : ℝ) ≤ M t ω} := by
    ext ω
    simp only [A, mem_ofPred_eq, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
      exists_exists_and_eq_and]
  rw [hset]
  refine (finite_nonnegative_submartingale_maximal ℱ M hM hMn _ ε).trans (ENNReal.ofReal_le_ofReal (hR _ ?_))
  apply Finset.sup_le
  intro t ht
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
  exact hu n


set_option backward.isDefEq.respectTransparency false in
lemma continuous_l2_martingale_integrable_horizon_envelope
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) :
    ∃ G : Ω → ℝ, Integrable G P ∧ (∀ ω, 0 ≤ G ω) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖M t ω‖ ≤ G ω := by
  classical
  let v := TopologicalSpace.denseSeq ℝ≥0
  let u := fun j => min (v j) T
  let A := fun k : ℕ => {ω | ∃ j, (2 : ℝ) ^ k ≤ ‖M (u j) ω‖}
  have hAm (k) : MeasurableSet (A k) := by
    simp only [A, ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      (((hM.stronglyMeasurable (u j)).mono (ℱ.le _)).measurable.norm)
  let F := fun ω => ∑' k : ℕ, (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ k) ω
  have hFm : Measurable F := Measurable.tsum fun k => measurable_const.indicator (hAm k)
  have hsq := real_martingale_square_submartingale ℱ M hM hM2
  have hcap (t) (ht : t ≤ T) : (∫ ω, M t ω ^ 2 ∂P) ≤ ∫ ω, M T ω ^ 2 ∂P := by
    calc
      _ ≤ ∫ ω, P[(fun ω => M T ω ^ 2) | ℱ t] ω ∂P :=
        integral_mono_ae (hM2 t).integrable_sq integrable_condExp (hsq.2.1 t T ht)
      _ = _ := integral_condExp (ℱ.le t)
  have htail (k : ℕ) : ((2 : ℝ≥0∞) ^ k) ^ 2 * P (A k) ≤
      ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) := by
    have hmax := countable_nonnegative_submartingale_maximal_on_horizon ℱ
      (fun t ω => M t ω ^ 2) hsq (fun _ _ => sq_nonneg _) T
      (∫ ω, M T ω ^ 2 ∂P) hcap u (fun j => min_le_right _ _) (((2 : ℝ≥0) ^ k) ^ 2)
    simp only [ENNReal.coe_pow, ENNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_ofNat] at hmax
    refine le_trans (mul_le_mul le_rfl (measure_mono ?_) zero_le zero_le) hmax
    rintro ω ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 2 ^ k) (norm_nonneg (M (u j) ω))).mpr hj
  have hterm (k : ℕ) : (∫⁻ ω, (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ k) ω ∂P) ≤
      ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) * (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [lintegral_indicator_const (hAm k)]
    have he : (2⁻¹ : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ k) ^ 2 = (2 : ℝ≥0∞) ^ k := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow]
      congr 1
      rw [pow_two, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by finiteness), one_mul]
    calc
      _ = (2⁻¹ : ℝ≥0∞) ^ k * (((2 : ℝ≥0∞) ^ k) ^ 2 * P (A k)) := by rw [← mul_assoc, he]
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k * ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) :=
        mul_le_mul le_rfl (htail k) zero_le zero_le
      _ = _ := mul_comm _ _
  have hFi : (∫⁻ ω, F ω ∂P) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ = ∑' k : ℕ, ∫⁻ ω, (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ k) ω ∂P :=
        lintegral_tsum fun k => (measurable_const.indicator (hAm k)).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) * (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∫ ω, M T ω ^ 2 ∂P) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      _ < ∞ := by finiteness
  let G := fun ω => 1 + 2 * (F ω).toReal
  have hGi : Integrable G P := (integrable_const (1 : ℝ)).add
    ((integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFi).const_mul 2)
  refine ⟨G, hGi, fun ω => by dsimp only [G]; positivity, ?_⟩
  filter_upwards [ae_lt_top hFm hFi, hMc] with ω hω hcont
  have hsamp (j : ℕ) : ‖M (u j) ω‖ ≤ G ω := by
    by_cases hsmall : ‖M (u j) ω‖ ≤ 1
    · exact hsmall.trans (by
        dsimp only [G]
        have hnon : 0 ≤ (F ω).toReal := ENNReal.toReal_nonneg
        linarith only [hnon])
    · obtain ⟨k, hk, hupper⟩ := exists_nat_pow_near (le_of_lt (lt_of_not_ge hsmall)) (by norm_num : (1 : ℝ) < 2)
      have hAk : ω ∈ A k := ⟨j, hk⟩
      have hlow : (2 : ℝ≥0∞) ^ k ≤ F ω := by
        calc
          _ = (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ k) ω := (indicator_of_mem hAk _).symm
          _ ≤ _ := by
            change (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ k) ω ≤
              ∑' l : ℕ, (A l).indicator (fun _ => (2 : ℝ≥0∞) ^ l) ω
            exact ENNReal.le_tsum (f := fun l : ℕ => (A l).indicator (fun _ => (2 : ℝ≥0∞) ^ l) ω) k
      have hreal : (2 : ℝ) ^ k ≤ (F ω).toReal := by
        simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hω.ne hlow
      have hp : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      dsimp only [G]
      linarith only [hupper, hreal, hp]
  intro t ht
  have hall : ∀ s : ℝ≥0, ‖M (min s T) ω‖ ≤ G ω := fun s =>
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on s
      (isClosed_le ((hcont.comp (continuous_id.min continuous_const)).norm) continuous_const) hsamp
  simpa only [min_eq_left ht] using hall t

set_option backward.isDefEq.respectTransparency false in
lemma bounded_drift_sde_pair_integrable_horizon_envelope
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (b c : (Fin n → ℝ) → Fin n → ℝ)
    (Cb Cc : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hc : ∀ z i, ‖c z i‖ ≤ (Cc : ℝ))
    (ξ : Ω → Fin n → ℝ) (X Y J K : ℝ≥0 → Ω → Fin n → ℝ)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hJmart : ∀ i, Martingale (fun t ω => J t ω i) ℱ P)
    (hKmart : ∀ i, Martingale (fun t ω => K t ω i) ℱ P)
    (hJ2 : ∀ i t, MemLp (fun ω => J t ω i) 2 P)
    (hK2 : ∀ i t, MemLp (fun ω => K t ω i) 2 P)
    (hXeq : ∀ᵐ ω ∂P, ∀ t i, X t ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i) + J t ω i)
    (hYeq : ∀ᵐ ω ∂P, ∀ t i, Y t ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i) + K t ω i)
    (T : ℝ≥0) :
    ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∑ i, |X t ω i - Y t ω i|) ≤ G ω := by
  classical
  have hj (i : Fin n) := continuous_l2_martingale_integrable_horizon_envelope ℱ
    (fun t ω => J t ω i) (hJmart i) (hJc.mono fun _ h => (continuous_apply i).comp h) (hJ2 i) T
  have hk (i : Fin n) := continuous_l2_martingale_integrable_horizon_envelope ℱ
    (fun t ω => K t ω i) (hKmart i) (hKc.mono fun _ h => (continuous_apply i).comp h) (hK2 i) T
  choose Gj hGji hGjn hGjb using hj
  choose Gk hGki hGkn hGkb using hk
  let G := fun ω => (n : ℝ) * ((Cb : ℝ) + (Cc : ℝ)) * (T : ℝ) + ∑ i, (Gj i ω + Gk i ω)
  refine ⟨G, (integrable_const _).add (integrable_finsetSum _ fun i _ => (hGji i).add (hGki i)), ?_⟩
  filter_upwards [hXeq, hYeq, ae_all_iff.mpr hGjb, ae_all_iff.mpr hGkb] with ω hx hy hgj hgk t ht
  have hbx (i : Fin n) : |∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i| ≤ (Cb : ℝ) * (T : ℝ) := by
    have hcap := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (t : ℝ)) measure_Ioc_lt_top (fun r _ => hb (X r.toNNReal ω) i)
    have hh : |∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i| ≤ (Cb : ℝ) * (t : ℝ) := by
      simpa only [Real.norm_eq_abs, Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero, mul_comm] using hcap
    exact hh.trans (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (T : ℝ) from ht) Cb.coe_nonneg)
  have hcy (i : Fin n) : |∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i| ≤ (Cc : ℝ) * (T : ℝ) := by
    have hcap := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (t : ℝ)) measure_Ioc_lt_top (fun r _ => hc (Y r.toNNReal ω) i)
    have hh : |∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i| ≤ (Cc : ℝ) * (t : ℝ) := by
      simpa only [Real.norm_eq_abs, Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero, mul_comm] using hcap
    exact hh.trans (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (T : ℝ) from ht) Cc.coe_nonneg)
  calc
    _ ≤ ∑ i : Fin n, ((Cb : ℝ) * (T : ℝ) + (Cc : ℝ) * (T : ℝ) + Gj i ω + Gk i ω) := by
      apply Finset.sum_le_sum
      intro i _
      have he : X t ω i - Y t ω i =
          ((∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i) + J t ω i) -
          ((∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i) + K t ω i) := by
        rw [hx t i, hy t i]
        ring
      rw [he]
      have h₁ := abs_sub_le
        ((∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i) + J t ω i)
        0 ((∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i) + K t ω i)
      simp only [sub_zero, zero_sub, abs_neg] at h₁
      have h₂ := abs_add_le (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i) (J t ω i)
      have h₃ := abs_add_le (∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i) (K t ω i)
      have h₄ := hgj i t ht
      have h₅ := hgk i t ht
      rw [Real.norm_eq_abs] at h₄ h₅
      linarith only [h₁, h₂, h₃, h₄, h₅, hbx i, hcy i]
    _ = G ω := by
      simp only [G, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

set_option backward.isDefEq.respectTransparency false in
lemma bounded_drift_sde_pair_expectation_and_time_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (b c : (Fin n → ℝ) → Fin n → ℝ)
    (Cb Cc : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hc : ∀ z i, ‖c z i‖ ≤ (Cc : ℝ))
    (ξ : Ω → Fin n → ℝ) (X Y J K : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hJmart : ∀ i, Martingale (fun t ω => J t ω i) ℱ P)
    (hKmart : ∀ i, Martingale (fun t ω => K t ω i) ℱ P)
    (hJ2 : ∀ i t, MemLp (fun ω => J t ω i) 2 P)
    (hK2 : ∀ i t, MemLp (fun ω => K t ω i) 2 P)
    (hXeq : ∀ᵐ ω ∂P, ∀ t i, X t ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i) + J t ω i)
    (hYeq : ∀ᵐ ω ∂P, ∀ t i, Y t ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), c (Y r.toNNReal ω) i) + K t ω i) :
    (∀ T : ℝ≥0, ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∑ i, |X t ω i - Y t ω i|) ≤ G ω) ∧
    (∀ t, Integrable (fun ω => ∑ i, |X t ω i - Y t ω i|) P) ∧
    Continuous (fun t => ∫ ω, ∑ i, |X t ω i - Y t ω i| ∂P) ∧
    ∀ T : ℝ≥0,
      Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) ∂P) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i| ∂P) := by
  have hG := bounded_drift_sde_pair_integrable_horizon_envelope ℱ n b c Cb Cc hb hc ξ X Y J K
    hJc hKc hJmart hKmart hJ2 hK2 hXeq hYeq
  exact ⟨hG, vector_l1_expectation_of_horizon_envelopes ℱ n X Y hXa hYa hXc hYc hG⟩

end LaguerreGeneral.Internal
