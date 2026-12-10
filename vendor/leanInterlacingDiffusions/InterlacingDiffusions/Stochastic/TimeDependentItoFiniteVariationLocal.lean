module
public import InterlacingDiffusions.Stochastic.TimeDependentItoFiniteVariationContinuous
public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariationLocal
import Mathlib.Tactic

/-! Actual common-time time-dependent vector Itô formula with continuous signed
Stieltjes drift and no deterministic amplitude or derivative caps.
The proof uses bundled LaguerreEvolution.Internal.ContinuousLocalItoObject and the receiving checked vector-local FV construction.
The actual augmented state keeps physical time when clipping spatial noise;
its actual finite-dimensional C² cutoff supplies both time and spatial jets.
The local output retains its full canonical clipping characterization. 
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

set_option backward.isDefEq.respectTransparency false in
theorem timeDependent_ito_C2_finiteVariation_continuous {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i T,
      (fun ω => X T ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i) T)
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) :
    ∃ J : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (J i) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J i t ω)) ∧
        ∃ G : ℕ → ℝ≥0 → Ω → ℝ,
          (∀ k, StronglyAdapted ℱ (G k) ∧ Martingale (G k) ℱ P ∧
            (∀ᵐ ω ∂P, Continuous (fun t => G k t ω)) ∧ (∀ t, MemLp (G k t) 2 P) ∧
              ∀ T, ∃ H : predictableL2Closure ℱ P,
                (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
                  horizonIntegrand (fun t ω => realAmplitudeClip k
                    (vectorPartial F (Sum.inr i) (timeSpaceState X t ω) * K t ω i)) T ∧
                    G k T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
          ∀ᵐ ω ∂P, ∀ T (k : ℕ),
            (∀ s ≤ T, ‖vectorPartial F (Sum.inr i) (timeSpaceState X s ω) * K s ω i‖ ≤ (k : ℝ)) →
              ∀ t ≤ T, J i t ω = G k t ω) ∧
      ∀ᵐ ω ∂P, ∀ T, F (timeSpaceState X T ω) - F (timeSpaceState X 0 ω) =
        (∑ i, J i T ω) +
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorPartial F (Sum.inl ()) (timeSpaceState X r.toNNReal ω)) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inr i) (timeSpaceState X r.toNNReal ω) * a r.toNNReal ω i) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (timeSpaceState X t ω) ∂(kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (timeSpaceState X t ω) ∂(kU i ω).measure))) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X r.toNNReal ω) * K r.toNNReal ω i ^ 2)
 := by
  classical
  let M : ι → ℝ≥0 → Ω → ℝ := fun i =>
    continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i)
  have hMspec (i) := continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i)
    (fun t ω => K t ω i) (hKa i) (hKc i)
  choose hMa hMc I hIf hchar using hMspec
  have hM0 (i) : M i 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i)
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let Kn : ℕ → ℝ≥0 → Ω → ι → ℝ := fun n t ω i => realAmplitudeClip n (K t ω i)
  have hKna (n i) : StronglyAdapted ℱ (fun t ω => Kn n t ω i) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa i t)
  have hKnc (n i) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω i) :=
    (hKc i).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hKbound (n : ℕ) (i : ι) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω i‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Filter.Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω i)
  let Xn : ℕ → ℝ≥0 → Ω → ι → ℝ := fun n t ω i => X t ω i - M i t ω + I i n t ω
  have hXna (n) : StronglyAdapted ℱ (Xn n) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (((hXi i t).sub (hMa i t)).add ((hIf i n).1 t)).measurable).stronglyMeasurable
  have hXnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Xn n t ω) := by
    filter_upwards [hXc, ae_all_iff.mpr hMc,
      ae_all_iff.mpr (fun i => (hIf i n).2.2.1)] with ω hXω hMω hIω
    exact continuous_pi fun i => (((continuous_apply i).comp hXω).sub (hMω i)).add (hIω i)
  have hI0 (i : ι) (n : ℕ) : I i n 0 =ᵐ[P] 0 := by
    obtain ⟨H, hH, hI⟩ := (hIf i n).2.2.2.2 0
    exact hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
  have hXnI (n : ℕ) (i : ι) (S : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => Kn n t ω i) S ∧
        (fun ω => Xn n S ω i - Xn n 0 ω i -
          (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H, hH, hI⟩ := (hIf i n).2.2.2.2 S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hXI i S, hM0 i, hI0 i n, hI] with ω hXω hMω hIω hISω
    change X S ω i - X 0 ω i - _ - (kL i ω S - kU i ω S) = M i S ω at hXω
    change M i 0 ω = 0 at hMω
    change I i n 0 ω = 0 at hIω
    dsimp only [Xn]
    linarith only [hXω, hMω, hIω, hISω]
  let V := timeSpaceState X
  let Vn := fun n => timeSpaceState (Xn n)
  have hVa : StronglyAdapted ℱ V := timeSpaceState_stronglyAdapted ℱ X hXa
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    hXc.mono fun ω h => timeSpaceState_continuous X ω h
  have hVna (n) : StronglyAdapted ℱ (Vn n) :=
    timeSpaceState_stronglyAdapted ℱ (Xn n) (hXna n)
  have hVnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Vn n t ω) :=
    (hXnc n).mono fun ω h => timeSpaceState_continuous (Xn n) ω h
  let W : ι → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial F (Sum.inr i) (V t ω) * K t ω i
  have hWa (i) : StronglyAdapted ℱ (W i) := fun t =>
    ((vectorPartial_continuous F hF (Sum.inr i)).comp_stronglyMeasurable (hVa t)).mul (hKa i t)
  have hWc (i) : ∀ᵐ ω ∂P, Continuous (fun t => W i t ω) := by
    filter_upwards [hVc, hKc i] with ω hXω hKω
    exact ((vectorPartial_continuous F hF (Sum.inr i)).comp hXω).mul hKω
  let J : ι → ℝ≥0 → Ω → ℝ := fun i =>
    continuousLocalIto (hB i) ℱ (hBa i) (hind i) (W i) (hWa i) (hWc i)
  have hJspec (i) := continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (W i) (hWa i) (hWc i)
  choose hJa hJc G hGf hJchar using hJspec
  have hcut (m : ℕ) := Analysis.exists_vector_C2_bounded_cutoff F hF (m : ℝ≥0)
  choose g hgc hgs hgb hjets using hcut
  choose C₁ C₂ hb₁ hb₂ using hgb
  have hbounded (n m : ℕ) := timeDependent_ito_C2_bounded_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint (Xn n) a (Kn n)
    (hXna n) (hXnc n) ha (hKna n) (hKnc n) (fun _ => n) (hKbound n)
    kL kU hkL hkU hkL0 hkU0 hRa (hXnI n) (g m) (hgc m) (C₁ m) (C₂ m)
    (Filter.Eventually.of_forall fun ω t i => hb₁ m (Vn n t ω) i)
    (Filter.Eventually.of_forall fun ω t i j => hb₂ m (Vn n t ω) i j)
  choose N hNs hF using hbounded
  let L : ℕ → ℕ → ι → ℝ≥0 → Ω → ℝ :=
    fun n m i t ω => vectorPartial (g m) (Sum.inr i) (Vn n t ω) * Kn n t ω i
  have hLa (n m i) : StronglyAdapted ℱ (L n m i) := fun t =>
    ((vectorPartial_continuous (g m) (hgc m) (Sum.inr i)).comp_stronglyMeasurable (hVna n t)).mul (hKna n i t)
  have hLc (n m i) : ∀ᵐ ω ∂P, Continuous (fun t => L n m i t ω) := by
    filter_upwards [hVnc n, hKnc n i] with ω hXω hKω
    exact ((vectorPartial_continuous (g m) (hgc m) (Sum.inr i)).comp hXω).mul hKω
  have hLb (n m : ℕ) (i : ι) :
      ∀ᵐ ω ∂P, ∀ t, ‖L n m i t ω‖ ≤ ((C₁ m * (n : ℝ≥0) : ℝ≥0) : ℝ) := by
    filter_upwards [hKbound n i] with ω hKω
    intro t
    simpa only [L, norm_mul, NNReal.coe_mul] using
      mul_le_mul (hb₁ m (Vn n t ω) (Sum.inr i)) (hKω t) (norm_nonneg _) (C₁ m).coe_nonneg
  have hJN (n m : ℕ) (i : ι) := continuousLocalIto_prefix_bounded_agreement
    (hB i) ℱ (hBa i) (hind i) (W i) (hWa i) (hWc i)
    (L n m i) (hLa n m i) (hLc n m i) (C₁ m * (n : ℝ≥0)) (hLb n m i)
    (N n m i) (hNs n m i).2.2.1 (hNs n m i).2.2.2.2
  have hFall := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun m : ℕ => hF n m))
  have hJNall := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun m : ℕ => ae_all_iff.mpr (hJN n m)))
  refine ⟨J, fun i => ⟨hJa i, hJc i, G i, hGf i, hJchar i⟩, ?_⟩
  filter_upwards [hVc, ae_all_iff.mpr hKc, ae_all_iff.mpr hchar, hFall, hJNall]
    with ω hVω hKω hcharω hFω hJNω
  intro T
  have hKvec : Continuous (fun t => K t ω) := continuous_pi hKω
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hKvec.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hVω.continuousOn
  let n : ℕ := ⌈C⌉₊
  let m : ℕ := ⌈D⌉₊
  have hKb (i : ι) (s : ℝ≥0) (hs : s ≤ T) : ‖K s ω i‖ ≤ (n : ℝ) :=
    (norm_le_pi_norm (K s ω) i).trans ((hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C))
  have hVb (s : ℝ≥0) (hs : s ≤ T) : ‖V s ω‖ ≤ ((m : ℝ≥0) : ℝ) :=
    (hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)
  have hXe (s : ℝ≥0) (hs : s ≤ T) : Xn n s ω = X s ω := by
    funext i
    dsimp only [Xn, M]
    rw [hcharω i T n (hKb i) s hs]
    ring
  have hKe (i : ι) (s : ℝ≥0) (hs : s ≤ T) : Kn n s ω i = K s ω i :=
    realAmplitudeClip_eq_of_bound n _ (hKb i s hs)
  have hVe (s : ℝ≥0) (hs : s ≤ T) : Vn n s ω = V s ω := by
    funext j
    cases j with
    | inl u => rfl
    | inr i => exact congrFun (hXe s hs) i
  have hweights (i : ι) : ∀ s ≤ T, W i s ω = L n m i s ω := by
    intro s hs
    dsimp only [W, L]
    rw [hVe s hs, hKe i s hs, (hjets m (V s ω) (hVb s hs)).2.1 (Sum.inr i)]
  have hJe : (∑ i, N n m i T ω) = ∑ i, J i T ω := by
    apply Finset.sum_congr rfl
    intro i _
    exact (hJNω n m i T (hweights i) T le_rfl).symm
  have hTime : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (g m) (Sum.inl ()) (Vn n r.toNNReal ω)) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inl ()) (V r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hVe _ hs, (hjets m (V r.toNNReal ω) (hVb _ hs)).2.1 (Sum.inl ())]
  have hDrift : (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (g m) (Sum.inr i) (Vn n r.toNNReal ω) * a r.toNNReal ω i) =
      ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inr i) (V r.toNNReal ω) * a r.toNNReal ω i := by
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hVe _ hs, (hjets m (V r.toNNReal ω) (hVb _ hs)).2.1 (Sum.inr i)]
  have hQuad : (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorSecondPartial (g m) (Sum.inr i) (Sum.inr i) (Vn n r.toNNReal ω) * Kn n r.toNNReal ω i ^ 2) =
      ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial F (Sum.inr i) (Sum.inr i) (V r.toNNReal ω) * K r.toNNReal ω i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hVe _ hs, hKe i _ hs, (hjets m (V r.toNNReal ω) (hVb _ hs)).2.2 (Sum.inr i) (Sum.inr i)]
  have hStieltjes (i : ι) (k : StieltjesFunction ℝ≥0) :
      (∫ t in Icc (0 : ℝ≥0) T, vectorPartial (g m) (Sum.inr i) (Vn n t ω) ∂k.measure) =
        ∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (V t ω) ∂k.measure := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only
    rw [hVe s hs.2, (hjets m (V s ω) (hVb s hs.2)).2.1 (Sum.inr i)]
  have hR : (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, vectorPartial (g m) (Sum.inr i) (Vn n t ω) ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, vectorPartial (g m) (Sum.inr i) (Vn n t ω) ∂(kU i ω).measure))) =
      ∑ i, ((∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (V t ω) ∂(kL i ω).measure) -
        (∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (V t ω) ∂(kU i ω).measure)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hStieltjes i (kL i ω), hStieltjes i (kU i ω)]
  have h := hFω n m T
  rw [show timeSpaceState (Xn n) = Vn n from rfl] at h
  rw [hVe T le_rfl, hVe 0 (bot_le), (hjets m (V T ω) (hVb T le_rfl)).1,
    (hjets m (V 0 ω) (hVb 0 (bot_le))).1, hTime, hDrift, hR, hQuad, hJe] at h
  exact h


end InterlacingDiffusions.Stochastic
