module

public import MatrixBougerol.LocalFiniteDriverItoSums

/-! Actual weighted state mesh sums for continuous adapted diffusion
coefficients, without amplitude or moment bounds. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.ContinuousFiniteDriverItoSums

/-- Eventual measurable agreement events suffice for localization; they
need not be monotone. This is an ordinary finite-measure approximation lemma. -/
theorem tendstoInMeasure_of_eventual_agreement
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (E : ℕ → Set Ω) (hE : ∀ r, MeasurableSet (E r))
    (hcover : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (F : ℕ → ℕ → Ω → ℝ) (G : ℕ → Ω → ℝ)
    (hconv : ∀ r, TendstoInMeasure P (F r) atTop (G r))
    (heq : ∀ r, ∀ᵐ ω ∂P, ω ∈ E r → (∀ n, f n ω = F r n ω) ∧ g ω = G r ω) :
    TendstoInMeasure P f atTop g := by
  let A := fun r => {ω | ∀ s : ℕ, r ≤ s → ω ∈ E s}
  have hAm (r) : MeasurableSet (A r) := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => hE s
  have hmono : Monotone A := fun r s hrs ω hω k hsk => hω k (hrs.trans hsk)
  have hc : ∀ᵐ ω ∂P, ∃ r, ω ∈ A r :=
    hcover.mono fun _ h => eventually_atTop.mp h
  exact tendstoInMeasure_of_local_agreement A hAm hmono hc f g F G hconv
    (fun r => (heq r).mono fun ω h hω => h (hω r le_rfl))

/-- No bound on the diffusion coefficients or the continuous adapted weight
is needed for the actual finite-driver first-order state mesh limit. -/
theorem continuous_finite_driver_weighted_state_sum_tendstoInMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (X a F : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hFa : StronglyAdapted ℱ F) (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) atTop
      (fun ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω) +
        ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j)
          F (K j) hFa (hKa j) hFc (hKc j) T ω) := by
  classical
  let L := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hs j := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  choose I hI hprefix using fun j => (hs j).2.2
  let Kr := fun (r : ℕ) j t ω => realAmplitudeClip r (K j t ω)
  have hKra r j : StronglyAdapted ℱ (Kr r j) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hKa j t)
  have hKrc r j : ∀ᵐ ω ∂P, Continuous (fun t => Kr r j t ω) :=
    (hKc j).mono fun _ hc => (realAmplitudeClip_continuous r).comp hc
  have hKrb r j : ∀ᵐ ω ∂P, ∀ t, ‖Kr r j t ω‖ ≤ (r : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound r (K j t ω)
  let Xr := fun r t ω => X t ω - (∑ j, L j t ω) + ∑ j, I j r t ω
  have hXra r : StronglyAdapted ℱ (Xr r) := fun t =>
    ((hXa t).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hs j).1 t)).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hI j r).1 t)
  have hL0 j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hI0 j r : I j r 0 =ᵐ[P] 0 := by
    obtain ⟨G, hG, hi⟩ := (hI j r).2.2.2.2 0
    exact hi.trans (ito_terminal_cutoff_zero (hB j).toIsPreBrownianReal
      ℱ (hBa j) (hind j) _ G hG)
  have hXrI r S : (fun ω => Xr r S ω - Xr r 0 ω -
      ∫ s in Ioc (0 : ℝ) (S : ℝ), a s.toNNReal ω) =ᵐ[P] fun ω => ∑ j, I j r S ω := by
    filter_upwards [hXI S, ae_all_iff.mpr hL0, ae_all_iff.mpr fun j => hI0 j r] with ω hx hl hi
    change X S ω - X 0 ω - _ = ∑ j, L j S ω at hx
    change X S ω - (∑ j, L j S ω) + (∑ j, I j r S ω) -
      (X 0 ω - (∑ j, L j 0 ω) + ∑ j, I j r 0 ω) - _ = ∑ j, I j r S ω
    have hz : (∑ j, L j 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hl j
    have hiz : (∑ j, I j r 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hi j
    rw [hz, hiz]
    linarith only [hx]
  let S := fun (Z : ℝ≥0 → Ω → ℝ) n ω =>
    ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
      (Z (uniformItoTime T n (k + 1)) ω - Z (uniformItoTime T n k) ω)
  let J := fun j => weightedLocalIto (hB j) ℱ (hBa j) (hind j)
    F (K j) hFa (hKa j) hFc (hKc j)
  let Jr := fun r j => weightedLocalIto (hB j) ℱ (hBa j) (hind j)
    F (Kr r j) hFa (hKra r j) hFc (hKrc r j)
  let E := fun r => {ω | (∀ j, J j T ω = Jr r j T ω) ∧ ∀ n, S X n ω = S (Xr r) n ω}
  have hSm (Z : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z) n : Measurable (S Z n) := by
    apply Finset.measurable_sum
    intro k hk
    exact ((hFa _).mono (ℱ.le _)).measurable.mul
      (((hZa _).mono (ℱ.le _)).measurable.sub ((hZa _).mono (ℱ.le _)).measurable)
  have hJm j : Measurable (J j T) :=
    ((weightedLocalIto_stronglyAdapted (hB j) ℱ (hBa j) (hind j)
      F (K j) hFa (hKa j) hFc (hKc j) T).mono (ℱ.le T)).measurable
  have hJrm r j : Measurable (Jr r j T) :=
    ((weightedLocalIto_stronglyAdapted (hB j) ℱ (hBa j) (hind j)
      F (Kr r j) hFa (hKra r j) hFc (hKrc r j) T).mono (ℱ.le T)).measurable
  have hEm r : MeasurableSet (E r) := by
    simp only [E, ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun j => measurableSet_eq_fun (hJm j) (hJrm r j)).inter
      (MeasurableSet.iInter fun n => measurableSet_eq_fun (hSm X hXa n) (hSm (Xr r) (hXra r) n))
  have hloc r j := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (fun t ω => F t ω * K j t ω) (fun t ω => F t ω * Kr r j t ω)
    (fun t => (hFa t).mul (hKa j t)) (fun t => (hFa t).mul (hKra r j t))
    ((hFc.and (hKc j)).mono fun _ h => h.1.mul h.2)
    ((hFc.and (hKrc r j)).mono fun _ h => h.1.mul h.2)
  have hcover : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [ae_all_iff.mpr hKc, ae_all_iff.mpr hprefix,
      ae_all_iff.mpr fun r => ae_all_iff.mpr (hloc r)] with ω hk hp hl
    have hc : Continuous (fun t => ∑ j, ‖K j t ω‖) :=
      continuous_finsetSum _ fun j _ => (hk j).norm
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
      hc.continuousOn
    refine eventually_atTop.2 ⟨⌈C⌉₊, fun r hr => ?_⟩
    have hcap j t (ht : t ≤ T) : ‖K j t ω‖ ≤ (r : ℝ) := by
      have hj : ‖K j t ω‖ ≤ ∑ k, ‖K k t ω‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (K k t ω)) (Finset.mem_univ j)
      exact hj.trans ((Real.le_norm_self _).trans ((hC t ⟨bot_le, ht⟩).trans
        ((Nat.le_ceil C).trans (by exact_mod_cast hr))))
    have hKe j t (ht : t ≤ T) : Kr r j t ω = K j t ω :=
      realAmplitudeClip_eq_of_bound r _ (hcap j t ht)
    have hXe t (ht : t ≤ T) : Xr r t ω = X t ω := by
      have he : (∑ j, L j t ω) = ∑ j, I j r t ω :=
        Finset.sum_congr rfl fun j _ => hp j T r (hcap j) t ht
      dsimp only [Xr]
      rw [he]
      ring
    constructor
    · intro j
      exact hl r j T (fun t ht => by rw [hKe j t ht]) T le_rfl
    · intro n
      apply Finset.sum_congr rfl
      intro k hk
      rw [hXe _ (uniformItoTime_le T n (k + 1) (Finset.mem_range.mp hk)),
        hXe _ (uniformItoTime_le T n k (Finset.mem_range.mp hk).le)]
  have hconv r := local_finite_driver_weighted_state_sum_tendstoInMeasure B hB ℱ hBa hind
    (Xr r) a F (hXra r) ha hFa hFc (Kr r) (hKra r) (hKrc r) (fun _ => r)
    (hKrb r) (fun j => I j r) (fun j => (hI j r).2.2.2.2) (hXrI r) T
  apply tendstoInMeasure_of_eventual_agreement E hEm hcover (S X)
    (fun ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω) + ∑ j, J j T ω)
    (fun r => S (Xr r))
    (fun r ω => (∫ s in Ioc (0 : ℝ) (T : ℝ), F s.toNNReal ω * a s.toNNReal ω) + ∑ j, Jr r j T ω)
    hconv
  intro r
  exact Eventually.of_forall fun ω he => ⟨he.2, congrArg (fun z => _ + z)
    (Finset.sum_congr rfl fun j _ => he.1 j)⟩

end MatrixBougerol.ContinuousFiniteDriverItoSums
