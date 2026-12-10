module

public import MatrixBougerol.FiniteDriverItoSums
public import MatrixBougerol.FiniteDriverWeightedStateCovariation
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula









@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.FiniteDriverItoSums
open MatrixBougerol.FiniteDriverStateCovariation
open MatrixBougerol.FiniteDriverWeightedStateCovariation

namespace MatrixBougerol.FiniteDriverVectorIto

theorem bounded_finite_driver_vector_ito_C2
    {Ω ι α : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ u v, u ≠ v → ∀ s t, s ≤ t →
      IndepFun (fun ω => B u t ω - B u s ω) (fun ω => B v t ω - B v s ω) P)
    (hjoint : ∀ u v, u ≠ v → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B u t ω - B u s ω, B v t ω - B v s ω)) inferInstance) (ℱ s) P)
    (X a : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (σ : ι → α → ℝ≥0 → Ω → ℝ)
    (hσa : ∀ i u, StronglyAdapted ℱ (σ i u))
    (hσc : ∀ i u, ∀ᵐ ω ∂P, Continuous (fun t => σ i u t ω)) (C : ι → α → ℝ≥0)
    (hσb : ∀ i u, ∀ᵐ ω ∂P, ∀ t, ‖σ i u t ω‖ ≤ (C i u : ℝ))
    (I : ι → α → ℝ≥0 → Ω → ℝ)
    (hI : ∀ i u S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (σ i u) S ∧
        I i u S =ᵐ[P] itoTerminalIsometry (hB u).toIsPreBrownianReal ℱ (hBa u) (hind u) G)
    (hXI : ∀ i S, (fun ω => X S ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω => ∑ u, I i u S ω)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ)) :
    ∃ J : ι → α → ℝ≥0 → Ω → ℝ,
      (∀ i u, StronglyAdapted ℱ (J i u) ∧ Martingale (J i u) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J i u t ω)) ∧ (∀ t, MemLp (J i u t) 2 P) ∧
          ∀ T, ∃ G : predictableL2Closure ℱ P,
            (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => vectorPartial f i (X t ω) * σ i u t ω) T ∧
                J i u T =ᵐ[P] itoTerminalIsometry (hB u).toIsPreBrownianReal ℱ (hBa u) (hind u) G) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω) - f (X 0 ω) =
        (∑ i, ∑ u, J i u T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i j (X r.toNNReal ω) *
            ∑ u, σ i u r.toNNReal ω * σ j u r.toNNReal ω) := by
  classical
  let L : ι → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial f i (X t ω)
  let W : ι → ι → ℝ≥0 → Ω → ℝ := fun i j t ω => vectorSecondPartial f i j (X t ω)
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t =>
    (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hWa (i j) : StronglyAdapted ℱ (W i j) := fun t =>
    (vectorSecondPartial_continuous f hf i j).comp_stronglyMeasurable (hXa t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) :=
    hXc.mono fun _ hc => (vectorPartial_continuous f hf i).comp hc
  have hWc (i j) : ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω) :=
    hXc.mono fun _ hc => (vectorSecondPartial_continuous f hf i j).comp hc
  have hLb (i) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ (C₁ : ℝ) := h₁.mono fun _ h t => h t i
  have hWb (i j) : ∀ᵐ ω ∂P, ∀ t, ‖W i j t ω‖ ≤ (C₂ : ℝ) := h₂.mono fun _ h t => h t i j
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hJa (i u) : StronglyAdapted ℱ (fun t ω => L i t ω * σ i u t ω) :=
    fun t => (hLa i t).mul (hσa i u t)
  have hJc (i u) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω * σ i u t ω) := by
    filter_upwards [hLc i, hσc i u] with ω hl hs
    exact hl.mul hs
  have hJb (i u) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω * σ i u t ω‖ ≤ ((C₁ * C i u : ℝ≥0) : ℝ) := by
    filter_upwards [hLb i, hσb i u] with ω hl hs
    intro t
    simpa only [norm_mul, NNReal.coe_mul] using
      mul_le_mul (hl t) (hs t) (norm_nonneg _) C₁.coe_nonneg
  have hex (i u) := exists_global_bounded_ito_terminal (hB u) ℱ (hBa u) (hind u)
    (fun t ω => L i t ω * σ i u t ω) (hJa i u) (hJc i u) (C₁ * C i u) (hJb i u)
  choose J hJadapt hJmart hJcont hJ2 hJI using hex
  let D : ι → ℝ≥0 → Ω → ℝ := fun i t ω =>
    ∫ r in Ioc (0 : ℝ) (t : ℝ), L i r.toNNReal ω * a r.toNNReal ω i
  let Z : ι → ι → ℝ≥0 → Ω → ℝ := fun i j t ω =>
    ∫ r in Ioc (0 : ℝ) (t : ℝ), W i j r.toNNReal ω *
    ∑ u, σ i u r.toNNReal ω * σ j u r.toNNReal ω
  let F := fun t ω => f (X t ω) - f (X 0 ω)
  let G := fun t ω => (∑ i, ∑ u, J i u t ω) + (∑ i, D i t ω) +
    (1 / 2 : ℝ) * (∑ i, ∑ j, Z i j t ω)
  have hfixed (T : ℝ≥0) : F T =ᵐ[P] G T := by
    let S := fun i n ω => ∑ k ∈ Finset.range (n + 1), L i (uniformItoTime T n k) ω *
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i)
    have hS (i) : TendstoInMeasure P (S i) atTop (fun ω => D i T ω + ∑ u, J i u T ω) :=
      bounded_finite_driver_weighted_state_sum_tendstoInMeasure B
        (fun u => (hB u).toIsPreBrownianReal) ℱ hBa hind
        (fun t ω => X t ω i) (fun t ω => a t ω i) (L i) (hXi i) (ha i)
        (hLa i) (hLc i) (σ i) (hσa i) (hσc i) C₁ (C i) (hLb i) (hσb i)
        (I i) (J i) (hI i) (hJI i) (hXI i) T
    have hXm (i t) : StronglyMeasurable (fun ω => X t ω i) := (hXi i t).mono (ℱ.le t)
    have hSm (i n) : StronglyMeasurable (S i n) := by
      apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact ((hLa i _).mono (ℱ.le _)).mul ((hXm i _).sub (hXm i _))
    have hST := finite_sum_tendstoInMeasure Finset.univ S
      (fun i ω => D i T ω + ∑ u, J i u T ω)
      (fun i _ n => (hSm i n).aestronglyMeasurable) (fun i _ => hS i)
    let Q := fun i j n ω => ∑ k ∈ Finset.range (n + 1), W i j (uniformItoTime T n k) ω *
      ((X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
        (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j))
    have hQm (i j n) : StronglyMeasurable (Q i j n) := by
      apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact ((hWa i j _).mono (ℱ.le _)).mul
        (((hXm i _).sub (hXm i _)).mul ((hXm j _).sub (hXm j _)))
    have hQij (i j) : TendstoInMeasure P (Q i j) atTop (Z i j T) :=
      bounded_finite_driver_weighted_state_covariation_tendstoInMeasure
        hB ℱ hBa hind hcross hjoint (σ i) (σ j) (hσa i) (hσa j) (hσc i) (hσc j)
        (C i) (C j) (hσb i) (hσb j) (I i) (I j) (hI i) (hI j)
        (fun t ω => X t ω i) (fun t ω => X t ω j)
        (fun t ω => a t ω i) (fun t ω => a t ω j)
        (hXi i) (hXi j) (ha i) (ha j) (hXI i) (hXI j)
        (W i j) (hWa i j) (hWc i j) C₂ (hWb i j) T
    let QR := fun i n ω => ∑ j, Q i j n ω
    have hQRm (i n) : StronglyMeasurable (QR i n) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ => hQm i j n
    have hQR (i) := finite_sum_tendstoInMeasure Finset.univ (Q i) (fun j => Z i j T)
      (fun j _ n => (hQm i j n).aestronglyMeasurable) (fun j _ => hQij i j)
    have hQT := finite_sum_tendstoInMeasure Finset.univ QR (fun i ω => ∑ j, Z i j T ω)
      (fun i _ n => (hQRm i n).aestronglyMeasurable) (fun i _ => hQR i)
    let QS := fun i n ω => ∑ k ∈ Finset.range (n + 1),
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2
    let VS := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ u, σ i u r.toNNReal ω * σ i u r.toNNReal ω
    have hQSi (i) : TendstoInMeasure P (QS i) atTop (VS i) := by
      simpa only [QS, VS, pow_two] using
        bounded_finite_driver_state_covariation_tendstoInMeasure hB ℱ hBa hind hcross hjoint
          (σ i) (σ i) (hσa i) (hσa i) (hσc i) (hσc i) (C i) (C i)
          (hσb i) (hσb i) (I i) (I i) (hI i) (hI i)
          (fun t ω => X t ω i) (fun t ω => X t ω i)
          (fun t ω => a t ω i) (fun t ω => a t ω i)
          (hXi i) (hXi i) (ha i) (ha i) (hXI i) (hXI i) T
    have hQSm (i n) : StronglyMeasurable (QS i n) := by
      apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact ((hXm i _).sub (hXm i _)).pow 2
    have hQS := finite_sum_tendstoInMeasure Finset.univ QS VS
      (fun i _ n => (hQSm i n).aestronglyMeasurable) (fun i _ => hQSi i)
    have hQS' : TendstoInMeasure P
        (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
          (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2)
        atTop (fun ω => ∑ i, VS i ω) := by
      convert hQS using 1
      ext n ω
      exact Finset.sum_comm
    have hRT := vector_taylor_remainder_tendstoInMeasure X
      (fun t => (hXa t).mono (ℱ.le t)) hXc f hf T (fun ω => ∑ i, VS i ω) hQS'
    obtain ⟨φ, hφ, hSa⟩ := hST.exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hQa⟩ := (hQT.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨χ, hχ, hRa⟩ := (hRT.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
    let ns := (φ ∘ ψ) ∘ χ
    filter_upwards [hSa, hQa, hRa] with ω hs hq hr
    have hs' := hs.comp (hψ.comp hχ).tendsto_atTop
    have hq' := hq.comp hχ.tendsto_atTop
    have hEq (n) : F T ω = (∑ i, S i n ω) +
        (1 / 2 : ℝ) * (∑ i, QR i n ω) +
          vectorTaylorSum f (fun k => X (uniformItoTime T n k) ω) (n + 1) := by
      have ht := finite_vector_taylor_mesh_identity f
        (fun k => X (uniformItoTime T n k) ω) (n + 1)
      rw [uniformItoTime_last, uniformItoTime_zero] at ht
      have hsEq : (∑ k ∈ Finset.range (n + 1), ∑ i,
          (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
            fderiv ℝ f (X (uniformItoTime T n k) ω) (Pi.single i 1)) = ∑ i, S i n ω := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [S, L, vectorPartial]
        ring
      have hqEq : (∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j,
          (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
            (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j) *
              fderiv ℝ (fderiv ℝ f) (X (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1)) =
          ∑ i, QR i n ω := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [QR, Q, W, vectorSecondPartial]
        ring
      rw [hsEq, hqEq] at ht
      exact ht
    have hlim := (hs'.add (hq'.const_mul (1 / 2 : ℝ))).add hr
    have hc := hlim.congr' (Filter.Eventually.of_forall fun n => (hEq (ns n)).symm)
    have hid := tendsto_nhds_unique tendsto_const_nhds hc
    change F T ω = (∑ i, ∑ u, J i u T ω) + (∑ i, D i T ω) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, Z i j T ω)
    simpa only [add_zero, Finset.sum_add_distrib, add_comm (∑ i, D i T ω)] using hid
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := by
    filter_upwards [hXc] with ω hx
    exact (hf.continuous.comp hx).sub continuous_const
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hLc,
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hWc i),
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hσc i),
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hJcont i)] with ω haω hl hw hs hj
    have hd (i) : Continuous (fun t => D i t ω) := by
      apply timeIntegralPrimitive_continuous
      intro u v
      exact (haω i u v).continuousOn_mul ((hl i).comp continuous_real_toNNReal).continuousOn
    have hz (i j) : Continuous (fun t => Z i j t ω) := by
      apply timeIntegralPrimitive_continuous
      intro u v
      apply Continuous.intervalIntegrable
      exact (((hw i j).comp continuous_real_toNNReal).mul
        (continuous_finsetSum _ fun q _ =>
          ((hs i q).comp continuous_real_toNNReal).mul
            ((hs j q).comp continuous_real_toNNReal)))
    exact ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun u _ => hj i u).add
      (continuous_finsetSum _ fun i _ => hd i)).add
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hz i j).const_mul _)
  refine ⟨J, fun i u => ⟨hJadapt i u, hJmart i u, hJcont i u, hJ2 i u, hJI i u⟩, ?_⟩
  exact continuous_process_indistinguishable F G hFc hGc hfixed

end MatrixBougerol.FiniteDriverVectorIto
