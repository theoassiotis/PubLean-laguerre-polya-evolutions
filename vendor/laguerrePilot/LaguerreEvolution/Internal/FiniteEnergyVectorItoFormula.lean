module

public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import LaguerreEvolution.Internal.LaguerreAbsoluteDifferenceIto
import Mathlib.Tactic

/-! Actual vector Itô formula with finite expected horizon noise energy.
The energy is produced from the supplied own-integrand terminal classes;
neither the state nor the diffusion has a deterministic amplitude bound. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma vector_ito_C2_finiteEnergy {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (hXI : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) T ∧
      (fun ω => X T ω i-X 0 ω i-∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ x i, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ x i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) :
    ∃ I : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
        ∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial f i (X t ω)*K t ω i) T ∧
          I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω)-f (X 0 ω) =
        (∑ i, I i T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω)*a r.toNNReal ω i) +
        (1/2 : ℝ)*(∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i i (X r.toNNReal ω)*K r.toNNReal ω i^2) := by
  classical
  let M := fun i => continuousLocalIto (hB i) ℱ (hBa i) (hind i)
    (fun t ω => K t ω i) (hKa i) (hKc i)
  have hMs (i) := continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i)
    (fun t ω => K t ω i) (hKa i) (hKc i)
  choose hMa hMc J hJf hchar using hMs
  have hM0 (i) : M i 0 =ᵐ[P] 0 := continuousLocalIto_zero_time (hB i) ℱ (hBa i) (hind i)
    (fun t ω => K t ω i) (hKa i) (hKc i)
  have hres (i) (T) : (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) =ᵐ[P] M i T := by
    obtain ⟨H,hH,hX⟩ := hXI i T
    exact hX.trans (continuousLocalIto_eq_own_terminal (hB i) ℱ (hBa i) (hind i)
      (fun t ω => K t ω i) (hKa i) (hKc i) T H hH).symm
  let Kn := fun (n : ℕ) t ω i => realAmplitudeClip n (K t ω i)
  have hKna (n) (i) : StronglyAdapted ℱ (fun t ω => Kn n t ω i) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa i t)
  have hKnc (n) (i) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω i) :=
    (hKc i).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hKnb (n : ℕ) (i) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω i‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ t => realAmplitudeClip_bound n (K t _ i)
  let Xn := fun (n : ℕ) t ω i => X t ω i-M i t ω+J i n t ω
  have hXna (n) : StronglyAdapted ℱ (Xn n) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr fun i =>
      ((((continuous_apply i).comp_stronglyMeasurable (hXa t)).sub (hMa i t)).add
        ((hJf i n).1 t)).measurable).stronglyMeasurable
  have hXnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Xn n t ω) := by
    filter_upwards [hXc,ae_all_iff.mpr hMc,
      ae_all_iff.mpr (fun i => (hJf i n).2.2.1)] with ω hXω hMω hJω
    exact continuous_pi fun i => (((continuous_apply i).comp hXω).sub (hMω i)).add (hJω i)
  have hJ0 (i) (n : ℕ) : J i n 0 =ᵐ[P] 0 := by
    obtain ⟨H,hH,hJ⟩ := (hJf i n).2.2.2.2 0
    exact hJ.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
  have hXnI (n : ℕ) (i) (T : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => Kn n t ω i) T ∧
      (fun ω => Xn n T ω i-Xn n 0 ω i-
        ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H,hH,hJ⟩ := (hJf i n).2.2.2.2 T
    refine ⟨H,hH,?_⟩
    filter_upwards [hres i T,hM0 i,hJ0 i n,hJ] with ω hXω hMω hJω hJTω
    change X T ω i-X 0 ω i-_ = M i T ω at hXω
    change M i 0 ω=0 at hMω
    change J i n 0 ω=0 at hJω
    dsimp only [Xn]
    linarith only [hXω,hMω,hJω,hJTω]
  have hbounded (n : ℕ) := vector_ito_C2_bounded_continuous B hB ℱ hBa hind hcross hjoint
    (Xn n) a (Kn n) (hXna n) (hXnc n) ha (hKna n) (hKnc n)
    (fun _ => (n : ℝ≥0)) (hKnb n) (hXnI n) f hf C₁ C₂
    (Eventually.of_forall fun _ _ i => h₁ _ i)
    (Eventually.of_forall fun _ _ i j => h₂ _ i j)
  choose N hN hF using hbounded
  let L := fun i t ω => vectorPartial f i (X t ω)*K t ω i
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t =>
    ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)).mul (hKa i t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := by
    filter_upwards [hXc,hKc i] with ω hx hk
    exact ((vectorPartial_continuous f hf i).comp hx).mul hk
  have hLE (i) (T) : Integrable (fun z => horizonIntegrand (L i) T z^2) (volume.prod P) := by
    obtain ⟨H,hH,_⟩ := hXI i T
    have hK2 : MemLp (horizonIntegrand (fun t ω => K t ω i) T) 2 (volume.prod P) :=
      (Lp.memLp H.val).ae_eq hH
    apply MemLp.integrable_sq
    apply (hK2.const_mul (C₁ : ℝ)).of_le
      (horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ (L i) (hLa i) (hLc i) T)
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ itoTimeWindow T
    · simp only [horizonIntegrand,indicator_of_mem hz,L,norm_mul,Real.norm_of_nonneg C₁.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (h₁ _ i) (norm_nonneg _)
    · simp only [horizonIntegrand,indicator_of_notMem hz,mul_zero,norm_zero,le_refl]
  let I := fun i => continuousLocalIto (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)
  have hIa (i) : StronglyAdapted ℱ (I i) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)).1
  have hIc (i) : ∀ᵐ ω ∂P, Continuous (fun t => I i t ω) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)).2.1
  let Ln := fun n i t ω => vectorPartial f i (Xn n t ω)*Kn n t ω i
  have hLna (n i) : StronglyAdapted ℱ (Ln n i) := fun t =>
    ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXna n t)).mul (hKna n i t)
  have hLnc (n i) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n i t ω) := by
    filter_upwards [hXnc n,hKnc n i] with ω hx hk
    exact ((vectorPartial_continuous f hf i).comp hx).mul hk
  have hLnb (n : ℕ) (i) : ∀ᵐ ω ∂P, ∀ t, ‖Ln n i t ω‖ ≤ ((C₁*(n : ℝ≥0) : ℝ≥0) : ℝ) := by
    filter_upwards [hKnb n i] with ω hKω
    intro t
    simpa only [Ln,norm_mul,NNReal.coe_mul] using
      mul_le_mul (h₁ (Xn n t ω) i) (hKω t) (norm_nonneg _) C₁.coe_nonneg
  have hIN (n : ℕ) (i) := continuousLocalIto_prefix_bounded_agreement
    (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)
    (Ln n i) (hLna n i) (hLnc n i) (C₁*(n : ℝ≥0)) (hLnb n i)
    (N n i) (hN n i).2.2.1 (hN n i).2.2.2.2
  refine ⟨I,fun i => ⟨hIa i,
    continuousLocalIto_martingale_of_finiteEnergy (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) (hLE i),
    hIc i,(fun T => continuousLocalIto_memLp_of_finiteEnergy
      (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) T (hLE i T)),
    continuousLocalIto_own_terminal_of_finiteEnergy
      (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) (hLE i)⟩,?_⟩
  filter_upwards [ae_all_iff.mpr hKc,ae_all_iff.mpr hchar,ae_all_iff.mpr hF,
    ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun i => hIN n i))]
    with ω hKω hcharω hFω hINω
  intro T
  have hKv : Continuous (fun t => K t ω) := continuous_pi fun i => hKω i
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hKv.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hKb (s : ℝ≥0) (hs : s ≤ T) (i) : ‖K s ω i‖ ≤ (n : ℝ) :=
    (norm_le_pi_norm (K s ω) i).trans ((hC s ⟨bot_le,hs⟩).trans (Nat.le_ceil C))
  have hXe (s : ℝ≥0) (hs : s ≤ T) : Xn n s ω=X s ω := by
    funext i
    dsimp only [Xn,M]
    rw [hcharω i T n (fun t ht => hKb t ht i) s hs]
    ring
  have hKe (s : ℝ≥0) (hs : s ≤ T) (i) : Kn n s ω i=K s ω i :=
    realAmplitudeClip_eq_of_bound n _ (hKb s hs i)
  have hIe (i) : I i T ω=N n i T ω := by
    apply hINω n i T _ T le_rfl
    intro s hs
    dsimp only [L,Ln]
    rw [hXe s hs,hKe s hs i]
  have hDrift (i) : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial f i (Xn n r.toNNReal ω)*a r.toNNReal ω i) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω)*a r.toNNReal ω i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [hXe _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hQuad (i) : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorSecondPartial f i i (Xn n r.toNNReal ω)*Kn n r.toNNReal ω i^2) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial f i i (X r.toNNReal ω)*K r.toNNReal ω i^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hXe _ hs,hKe _ hs i]
  have h := hFω n T
  rw [hXe T le_rfl,hXe 0 (bot_le)] at h
  simpa only [hDrift,hQuad,← hIe] using h

end LaguerreGeneral.Internal
