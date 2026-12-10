module

public import MatrixBougerol.FiniteDriverItoSums
public import MatrixBougerol.ContinuousLocalItoLocality
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
public import Mathlib.Topology.DenseEmbedding

/-!
# Local weighted Itô sums without a deterministic state bound

The test process is continuous and adapted, with no amplitude or moment bound.
Its product with a bounded diffusion coefficient is integrated by the actual
continuous local integral. Measurable dense-prefix events exhaust continuous
paths on a compact horizon. They transfer the bounded clipped-test mesh limits
to the unbounded test without stopping or discontinuous integrands.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace MatrixBougerol.LocalFiniteDriverItoSums

open LaguerreGeneral.Internal FiniteDriverItoSums

/-- A proved localization principle for convergence in measure. -/
theorem tendstoInMeasure_of_local_agreement
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (E : ℕ → Set Ω) (hE : ∀ m, MeasurableSet (E m)) (hmono : Monotone E)
    (hcover : ∀ᵐ ω ∂P, ∃ m, ω ∈ E m)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (F : ℕ → ℕ → Ω → ℝ) (G : ℕ → Ω → ℝ)
    (hconv : ∀ m, TendstoInMeasure P (F m) atTop (G m))
    (heq : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → (∀ n, f n ω = F m n ω) ∧ g ω = G m ω) :
    TendstoInMeasure P f atTop g := by
  have hnull : P (⋂ m, (E m)ᶜ) = 0 := by
    have hs : (⋂ m, (E m)ᶜ) = {ω | ¬∃ m, ω ∈ E m} := by ext ω; simp
    rw [hs]
    exact ae_iff.mp hcover
  have hcompl : Tendsto (fun m => P (E m)ᶜ) atTop (nhds 0) := by
    have hc := tendsto_measure_iInter_atTop (fun m => (hE m).compl.nullMeasurableSet)
      (fun m n hmn => Set.compl_subset_compl.mpr (hmono hmn)) ⟨0, measure_ne_top P _⟩
    simpa only [Function.comp_def, hnull] using hc
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.div_pos_iff.mpr ⟨hδ.ne', by norm_num⟩
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp hcompl (δ / 2) hhalf).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hconv m ε hε) (δ / 2) hhalf] with n hn
  have hsub : {ω | ε ≤ edist (f n ω) (g ω)} ≤ᵐ[P]
      (E m)ᶜ ∪ {ω | ε ≤ edist (F m n ω) (G m ω)} := by
    filter_upwards [heq m] with ω he
    intro hbad
    by_cases hmem : ω ∈ E m
    · apply Or.inr
      change ε ≤ edist (F m n ω) (G m ω)
      simpa only [(he hmem).1 n, (he hmem).2] using hbad
    · exact Or.inl hmem
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hm hn).trans_eq (ENNReal.add_halves δ)))

/-- The actual local integral of a product integrand, with its derived
adaptedness and continuity supplied internally. -/
noncomputable def weightedLocalIto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (F K : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F) (hKa : StronglyAdapted ℱ K)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto hB ℱ hBa hind (fun t ω => F t ω * K t ω)
    (fun t => (hFa t).mul (hKa t))
    ((hFc.and hKc).mono fun _ h => h.1.mul h.2)

theorem weightedLocalIto_stronglyAdapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (F K : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F) (hKa : StronglyAdapted ℱ K)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    StronglyAdapted ℱ (weightedLocalIto hB ℱ hBa hind F K hFa hKa hFc hKc) :=
  (continuousLocalIto_spec hB ℱ hBa hind _ _ _).1

theorem weightedLocalIto_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (F K : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F) (hKa : StronglyAdapted ℱ K)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => weightedLocalIto hB ℱ hBa hind F K hFa hKa hFc hKc t ω) :=
  (continuousLocalIto_spec hB ℱ hBa hind _ _ _).2.1

/-- The first-order finite-driver sum limit without any deterministic bound
on the continuous adapted test process. Diffusion bounds remain explicit. -/
theorem local_finite_driver_weighted_state_sum_tendstoInMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (X a F : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hFa : StronglyAdapted ℱ F) (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (CK : ι → ℝ≥0)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (CK j : ℝ))
    (I : ι → ℝ≥0 → Ω → ℝ)
    (hI : ∀ j S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K j) S ∧
        I j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H)
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, I j S ω)
    (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) atTop
      (fun ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω) +
        ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) F (K j) hFa (hKa j) hFc (hKc j) T ω) := by
  classical
  let Fn := fun (m : ℕ) t ω => realAmplitudeClip m (F t ω)
  have hFna (m) : StronglyAdapted ℱ (Fn m) := fun t =>
    (realAmplitudeClip_continuous m).comp_stronglyMeasurable (hFa t)
  have hFnc (m) : ∀ᵐ ω ∂P, Continuous (fun t => Fn m t ω) :=
    hFc.mono fun _ h => (realAmplitudeClip_continuous m).comp h
  have hFnb (m) : ∀ᵐ ω ∂P, ∀ t, ‖Fn m t ω‖ ≤ (m : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound m (F t ω)
  have hLna (m j) : StronglyAdapted ℱ (fun t ω => Fn m t ω * K j t ω) :=
    fun t => (hFna m t).mul (hKa j t)
  have hLnc (m j) : ∀ᵐ ω ∂P, Continuous (fun t => Fn m t ω * K j t ω) := by
    filter_upwards [hFnc m, hKc j] with ω hf hk
    exact hf.mul hk
  have hLnb (m j) : ∀ᵐ ω ∂P, ∀ t,
      ‖Fn m t ω * K j t ω‖ ≤ (((m : ℝ≥0) * CK j : ℝ≥0) : ℝ) := by
    filter_upwards [hFnb m, hKb j] with ω hf hk
    intro t
    simpa only [norm_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      mul_le_mul (hf t) (hk t) (norm_nonneg _) (Nat.cast_nonneg m)
  have hex (m j) := exists_global_bounded_ito_terminal (hB j) ℱ (hBa j) (hind j)
    (fun t ω => Fn m t ω * K j t ω) (hLna m j) (hLnc m j) ((m : ℝ≥0) * CK j) (hLnb m j)
  choose J hJa hJm hJc hJ2 hJI using hex
  have hloc (m j) := continuousLocalIto_prefix_bounded_agreement (hB j) ℱ (hBa j) (hind j)
    (fun t ω => F t ω * K j t ω) (fun t => (hFa t).mul (hKa j t))
    ((hFc.and (hKc j)).mono fun _ h => h.1.mul h.2)
    (fun t ω => Fn m t ω * K j t ω) (hLna m j) (hLnc m j)
    ((m : ℝ≥0) * CK j) (hLnb m j) (J m j) (hJc m j) (hJI m j)
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let q := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let E := fun m : ℕ => {ω | ∀ k : ℕ, ‖F (q k).val ω‖ ≤ (m : ℝ)}
  have hEm (m) : MeasurableSet (E m) := by
    change MeasurableSet {ω | ∀ k : ℕ, ‖F (q k).val ω‖ ≤ (m : ℝ)}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_le (((hFa _).mono (ℱ.le _)).measurable.norm) measurable_const
  have hEbound (m ω) (hc : Continuous (fun t => F t ω)) (he : ω ∈ E m) :
      ∀ t ≤ T, ‖F t ω‖ ≤ (m : ℝ) := by
    intro t ht
    have hd : DenseRange q := TopologicalSpace.denseRange_denseSeq _
    have hall : ∀ u : Icc (0 : ℝ≥0) T, ‖F u.val ω‖ ≤ (m : ℝ) := by
      intro u
      exact hd.induction_on u
        (isClosed_le ((hc.comp continuous_subtype_val).norm) continuous_const) he
    exact hall ⟨t, bot_le, ht⟩
  have hEmono : Monotone E := by
    intro m n hmn ω hm k
    exact (hm k).trans (by exact_mod_cast hmn)
  have hcover : ∀ᵐ ω ∂P, ∃ m, ω ∈ E m := by
    filter_upwards [hFc] with ω hc
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨⌈C⌉₊, fun k => (hC _ (q k).property).trans (Nat.le_ceil C)⟩
  let Z := fun n ω => ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
    (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)
  let Zn := fun m n ω => ∑ k ∈ Finset.range (n + 1), Fn m (uniformItoTime T n k) ω *
    (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)
  let g := fun ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω) +
    ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) F (K j) hFa (hKa j) hFc (hKc j) T ω
  let gn := fun m ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), Fn m r.toNNReal ω * a r.toNNReal ω) +
    ∑ j, J m j T ω
  have hconv (m) : TendstoInMeasure P (Zn m) atTop (gn m) :=
    bounded_finite_driver_weighted_state_sum_tendstoInMeasure B
      (fun j => (hB j).toIsPreBrownianReal) ℱ hBa hind X a (Fn m) hXa ha
      (hFna m) (hFnc m) K hKa hKc m CK (hFnb m) hKb I (J m) hI (hJI m) hXI T
  apply tendstoInMeasure_of_local_agreement E hEm hEmono hcover Z g Zn gn hconv
  intro m
  filter_upwards [hFc, ae_all_iff.mpr (fun j => hloc m j)] with ω hc hl
  intro he
  have hbnd := hEbound m ω hc he
  have heF (t : ℝ≥0) (ht : t ≤ T) : Fn m t ω = F t ω :=
    realAmplitudeClip_eq_of_bound m _ (hbnd t ht)
  constructor
  · intro n
    apply Finset.sum_congr rfl
    intro k hk
    rw [heF _ (uniformItoTime_le T n k (Finset.mem_range.mp hk).le)]
  · have hd : (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), Fn m r.toNNReal ω * a r.toNNReal ω := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change F r.toNNReal ω * a r.toNNReal ω = Fn m r.toNNReal ω * a r.toNNReal ω
      rw [heF _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
    have hj (j) : weightedLocalIto (hB j) ℱ (hBa j) (hind j) F (K j) hFa (hKa j) hFc (hKc j) T ω =
        J m j T ω :=
      hl j T (fun t ht => by rw [heF t ht]) T le_rfl
    exact congrArg₂ (· + ·) hd (Finset.sum_congr rfl fun j _ => hj j)

end MatrixBougerol.LocalFiniteDriverItoSums
