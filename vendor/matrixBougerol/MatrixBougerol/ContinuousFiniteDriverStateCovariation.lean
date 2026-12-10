module

public import MatrixBougerol.ContinuousFiniteDriverItoSums
public import MatrixBougerol.FiniteDriverWeightedStateCovariation

/-! Actual weighted finite-driver state cross-variation for continuous
adapted coefficients and weights, with no amplitude or moment bounds. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousFiniteDriverItoSums
open MatrixBougerol.FiniteDriverWeightedStateCovariation

namespace MatrixBougerol.ContinuousFiniteDriverStateCovariation

/-- Weighted state cross-variation is produced from the actual finite-driver
canonical SDE residuals. All coefficients and the weight may be unbounded. -/
theorem continuous_finite_driver_weighted_state_covariation_tendstoInMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (hHa : ∀ j, StronglyAdapted ℱ (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (X Y a b : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (hYI : ∀ S, (fun ω => Y S ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j) S ω)
    (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1), F (uniformItoTime T n i) ω *
        ((X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
          (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω))) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        F r.toNNReal ω * ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) := by
  classical
  let LK := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  let LH := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j)
  have hsK j := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hsH j := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j)
  choose IK hIK hKprefix using fun j => (hsK j).2.2
  choose IH hIH hHprefix using fun j => (hsH j).2.2
  let Kr := fun (r : ℕ) j t ω => realAmplitudeClip r (K j t ω)
  let Hr := fun (r : ℕ) j t ω => realAmplitudeClip r (H j t ω)
  let Fr := fun (r : ℕ) t ω => realAmplitudeClip r (F t ω)
  have hKra r j : StronglyAdapted ℱ (Kr r j) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hKa j t)
  have hHra r j : StronglyAdapted ℱ (Hr r j) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hHa j t)
  have hFra r : StronglyAdapted ℱ (Fr r) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hFa t)
  have hKrc r j : ∀ᵐ ω ∂P, Continuous (fun t => Kr r j t ω) :=
    (hKc j).mono fun _ hc => (realAmplitudeClip_continuous r).comp hc
  have hHrc r j : ∀ᵐ ω ∂P, Continuous (fun t => Hr r j t ω) :=
    (hHc j).mono fun _ hc => (realAmplitudeClip_continuous r).comp hc
  have hFrc r : ∀ᵐ ω ∂P, Continuous (fun t => Fr r t ω) :=
    hFc.mono fun _ hc => (realAmplitudeClip_continuous r).comp hc
  have hKrb r j : ∀ᵐ ω ∂P, ∀ t, ‖Kr r j t ω‖ ≤ (r : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound r (K j t ω)
  have hHrb r j : ∀ᵐ ω ∂P, ∀ t, ‖Hr r j t ω‖ ≤ (r : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound r (H j t ω)
  have hFrb r : ∀ᵐ ω ∂P, ∀ t, ‖Fr r t ω‖ ≤ (r : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound r (F t ω)
  let Xr := fun r t ω => X t ω - (∑ j, LK j t ω) + ∑ j, IK j r t ω
  let Yr := fun r t ω => Y t ω - (∑ j, LH j t ω) + ∑ j, IH j r t ω
  have hXra r : StronglyAdapted ℱ (Xr r) := fun t =>
    ((hXa t).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hsK j).1 t)).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hIK j r).1 t)
  have hYra r : StronglyAdapted ℱ (Yr r) := fun t =>
    ((hYa t).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hsH j).1 t)).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hIH j r).1 t)
  have hLK0 j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hLH0 j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j)
  have hIK0 j r : IK j r 0 =ᵐ[P] 0 := by
    obtain ⟨G, hG, hi⟩ := (hIK j r).2.2.2.2 0
    exact hi.trans (ito_terminal_cutoff_zero (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) _ G hG)
  have hIH0 j r : IH j r 0 =ᵐ[P] 0 := by
    obtain ⟨G, hG, hi⟩ := (hIH j r).2.2.2.2 0
    exact hi.trans (ito_terminal_cutoff_zero (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) _ G hG)
  have hXrI r S : (fun ω => Xr r S ω - Xr r 0 ω -
      ∫ s in Ioc (0 : ℝ) (S : ℝ), a s.toNNReal ω) =ᵐ[P] fun ω => ∑ j, IK j r S ω := by
    filter_upwards [hXI S, ae_all_iff.mpr hLK0, ae_all_iff.mpr fun j => hIK0 j r] with ω hx hl hi
    change X S ω - X 0 ω - _ = ∑ j, LK j S ω at hx
    change X S ω - (∑ j, LK j S ω) + (∑ j, IK j r S ω) -
      (X 0 ω - (∑ j, LK j 0 ω) + ∑ j, IK j r 0 ω) - _ = ∑ j, IK j r S ω
    have hz : (∑ j, LK j 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hl j
    have hiz : (∑ j, IK j r 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hi j
    rw [hz, hiz]
    linarith only [hx]
  have hYrI r S : (fun ω => Yr r S ω - Yr r 0 ω -
      ∫ s in Ioc (0 : ℝ) (S : ℝ), b s.toNNReal ω) =ᵐ[P] fun ω => ∑ j, IH j r S ω := by
    filter_upwards [hYI S, ae_all_iff.mpr hLH0, ae_all_iff.mpr fun j => hIH0 j r] with ω hy hl hi
    change Y S ω - Y 0 ω - _ = ∑ j, LH j S ω at hy
    change Y S ω - (∑ j, LH j S ω) + (∑ j, IH j r S ω) -
      (Y 0 ω - (∑ j, LH j 0 ω) + ∑ j, IH j r 0 ω) - _ = ∑ j, IH j r S ω
    have hz : (∑ j, LH j 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hl j
    have hiz : (∑ j, IH j r 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hi j
    rw [hz, hiz]
    linarith only [hy]
  let S := fun (U V W : ℝ≥0 → Ω → ℝ) n ω =>
    ∑ i ∈ Finset.range (n + 1), W (uniformItoTime T n i) ω *
      ((U (uniformItoTime T n (i + 1)) ω - U (uniformItoTime T n i) ω) *
        (V (uniformItoTime T n (i + 1)) ω - V (uniformItoTime T n i) ω))
  let ρ := fun t ω => F t ω * ∑ j, K j t ω * H j t ω
  let ρr := fun r t ω => Fr r t ω * ∑ j, Kr r j t ω * Hr r j t ω
  have hρa : StronglyAdapted ℱ ρ := fun t => (hFa t).mul
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hHa j t))
  have hρra r : StronglyAdapted ℱ (ρr r) := fun t => (hFra r t).mul
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKra r j t).mul (hHra r j t))
  have hρc : ∀ᵐ ω ∂P, Continuous (fun t => ρ t ω) := by
    filter_upwards [hFc, ae_all_iff.mpr hKc, ae_all_iff.mpr hHc] with ω hf hk hh
    exact hf.mul (continuous_finsetSum _ fun j _ => (hk j).mul (hh j))
  have hρrc r : ∀ᵐ ω ∂P, Continuous (fun t => ρr r t ω) := by
    filter_upwards [hFrc r, ae_all_iff.mpr (hKrc r), ae_all_iff.mpr (hHrc r)] with ω hf hk hh
    exact hf.mul (continuous_finsetSum _ fun j _ => (hk j).mul (hh j))
  let Q := fun (C : ℝ≥0 → Ω → ℝ) => uniformTimeWeightSum C T
  let E := fun r => {ω | (∀ n, S X Y F n ω = S (Xr r) (Yr r) (Fr r) n ω) ∧
    ∀ n, Q ρ n ω = Q (ρr r) n ω}
  have hSm (U V W : ℝ≥0 → Ω → ℝ) (hUa : StronglyAdapted ℱ U)
      (hVa : StronglyAdapted ℱ V) (hWa : StronglyAdapted ℱ W) n : Measurable (S U V W n) := by
    apply Finset.measurable_sum
    intro i hi
    exact ((hWa _).mono (ℱ.le _)).measurable.mul
      ((((hUa _).mono (ℱ.le _)).measurable.sub ((hUa _).mono (ℱ.le _)).measurable).mul
        (((hVa _).mono (ℱ.le _)).measurable.sub ((hVa _).mono (ℱ.le _)).measurable))
  have hQm (C : ℝ≥0 → Ω → ℝ) (hCa : StronglyAdapted ℱ C) n : Measurable (Q C n) := by
    apply Finset.measurable_sum
    intro i hi
    exact ((hCa _).mono (ℱ.le _)).measurable.mul_const _
  have hEm r : MeasurableSet (E r) := by
    simp only [E, ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun n => measurableSet_eq_fun (hSm X Y F hXa hYa hFa n)
      (hSm (Xr r) (Yr r) (Fr r) (hXra r) (hYra r) (hFra r) n)).inter
      (MeasurableSet.iInter fun n => measurableSet_eq_fun (hQm ρ hρa n) (hQm (ρr r) (hρra r) n))
  have hcover : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [hFc, ae_all_iff.mpr hKc, ae_all_iff.mpr hHc,
      ae_all_iff.mpr hKprefix, ae_all_iff.mpr hHprefix] with ω hf hk hh hkp hhp
    let C := fun t => ‖F t ω‖ + ∑ j, (‖K j t ω‖ + ‖H j t ω‖)
    have hc : Continuous C := hf.norm.add
      (continuous_finsetSum _ fun j _ => (hk j).norm.add (hh j).norm)
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
      hc.continuousOn
    refine eventually_atTop.2 ⟨⌈D⌉₊, fun r hr => ?_⟩
    have hcap t (ht : t ≤ T) : C t ≤ (r : ℝ) :=
      (Real.le_norm_self _).trans ((hD t ⟨bot_le, ht⟩).trans
        ((Nat.le_ceil D).trans (by exact_mod_cast hr)))
    have hpair j t : ‖K j t ω‖ + ‖H j t ω‖ ≤ ∑ k, (‖K k t ω‖ + ‖H k t ω‖) :=
      Finset.single_le_sum (fun k _ => add_nonneg (norm_nonneg (K k t ω)) (norm_nonneg (H k t ω)))
        (Finset.mem_univ j)
    have hKb j t (ht : t ≤ T) : ‖K j t ω‖ ≤ (r : ℝ) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans ((hpair j t).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hcap t ht)))
    have hHb j t (ht : t ≤ T) : ‖H j t ω‖ ≤ (r : ℝ) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans ((hpair j t).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hcap t ht)))
    have hFb t (ht : t ≤ T) : ‖F t ω‖ ≤ (r : ℝ) :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
        add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hcap t ht)
    have hKe j t (ht : t ≤ T) : Kr r j t ω = K j t ω :=
      realAmplitudeClip_eq_of_bound r _ (hKb j t ht)
    have hHe j t (ht : t ≤ T) : Hr r j t ω = H j t ω :=
      realAmplitudeClip_eq_of_bound r _ (hHb j t ht)
    have hFe t (ht : t ≤ T) : Fr r t ω = F t ω :=
      realAmplitudeClip_eq_of_bound r _ (hFb t ht)
    have hXe t (ht : t ≤ T) : Xr r t ω = X t ω := by
      have he : (∑ j, LK j t ω) = ∑ j, IK j r t ω :=
        Finset.sum_congr rfl fun j _ => hkp j T r (hKb j) t ht
      dsimp only [Xr]
      rw [he]
      ring
    have hYe t (ht : t ≤ T) : Yr r t ω = Y t ω := by
      have he : (∑ j, LH j t ω) = ∑ j, IH j r t ω :=
        Finset.sum_congr rfl fun j _ => hhp j T r (hHb j) t ht
      dsimp only [Yr]
      rw [he]
      ring
    have hρe t (ht : t ≤ T) : ρr r t ω = ρ t ω := by
      change Fr r t ω * (∑ j, Kr r j t ω * Hr r j t ω) = _
      rw [hFe t ht]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hKe j t ht, hHe j t ht]
    constructor
    · intro n
      apply Finset.sum_congr rfl
      intro i hi
      have hleft := uniformItoTime_le T n i (Finset.mem_range.mp hi).le
      have hright := uniformItoTime_le T n (i + 1) (Finset.mem_range.mp hi)
      rw [hFe _ hleft, hXe _ hright, hXe _ hleft, hYe _ hright, hYe _ hleft]
    · intro n
      apply Finset.sum_congr rfl
      intro i hi
      rw [hρe _ (uniformItoTime_le T n i (Finset.mem_range.mp hi).le)]
  have hconv r := bounded_finite_driver_weighted_state_covariation_tendstoInMeasure
    hB ℱ hBa hind hcross hjoint (Kr r) (Hr r) (hKra r) (hHra r) (hKrc r) (hHrc r)
    (fun _ => r) (fun _ => r) (hKrb r) (hHrb r) (fun j => IK j r) (fun j => IH j r)
    (fun j => (hIK j r).2.2.2.2) (fun j => (hIH j r).2.2.2.2)
    (Xr r) (Yr r) a b (hXra r) (hYra r) ha hb (hXrI r) (hYrI r)
    (Fr r) (hFra r) (hFrc r) r (hFrb r) T
  have hQ : ∀ᵐ ω ∂P, Tendsto (fun n => Q ρ n ω) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) (T : ℝ), ρ s.toNNReal ω)) :=
    uniformTimeWeightSum_tendsto_ae ρ T hρc
  have hQr r : ∀ᵐ ω ∂P, Tendsto (fun n => Q (ρr r) n ω) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) (T : ℝ), ρr r s.toNNReal ω)) :=
    uniformTimeWeightSum_tendsto_ae (ρr r) T (hρrc r)
  apply tendstoInMeasure_of_eventual_agreement E hEm hcover (S X Y F)
    (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), ρ s.toNNReal ω)
    (fun r => S (Xr r) (Yr r) (Fr r))
    (fun r ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), ρr r s.toNNReal ω) hconv
  intro r
  filter_upwards [hQ, hQr r] with ω hq hqr
  intro he
  refine ⟨he.1, ?_⟩
  have hseq : (fun n => Q ρ n ω) = (fun n => Q (ρr r) n ω) := funext he.2
  rw [hseq] at hq
  exact tendsto_nhds_unique hq hqr

/-- The unweighted state cross-variation limit, with no diffusion or moment
bounds. This is the constant-weight specialization of the genuine weighted limit. -/
theorem continuous_finite_driver_state_covariation_tendstoInMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (hHa : ∀ j, StronglyAdapted ℱ (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (X Y a b : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (hYI : ∀ S, (fun ω => Y S ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j) S ω)
    (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1),
        (X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
          (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω)) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ j,
        K j r.toNNReal ω * H j r.toNNReal ω) := by
  simpa only [one_mul] using
    continuous_finite_driver_weighted_state_covariation_tendstoInMeasure hB ℱ hBa hind
      hcross hjoint K H hKa hHa hKc hHc X Y a b hXa hYa ha hb hXI hYI
      (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) T

end MatrixBougerol.ContinuousFiniteDriverStateCovariation
