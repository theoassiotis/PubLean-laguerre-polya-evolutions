module

public import MatrixBougerol.ContinuousFiniteDriverStateCovariation
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import LaguerreEvolution.Internal.VectorItoTaylorRemainder

/-! The genuine fixed-time spatial C² Itô formula for a finite vector driven
by a shared finite Brownian family. All stochastic integrals are the actual
canonical continuous local integrals. No state, coefficient, derivative,
amplitude, or moment bound is imposed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousFiniteDriverItoSums
open MatrixBougerol.ContinuousFiniteDriverStateCovariation

namespace MatrixBougerol.GeneralContinuousVectorIto

/-- The actual first-derivative weighted integral in the vector Itô formula. -/
noncomputable def partialIto
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → α → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (f : (α → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : α) : ℝ≥0 → Ω → ℝ :=
  weightedLocalIto hB ℱ hBa hind (fun t ω => vectorPartial f i (X t ω)) K
    (fun t => (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)) hKa
    (hXc.mono fun _ hc => (vectorPartial_continuous f hf i).comp hc) hKc

/-- Fixed-time vector Itô formula with the full shared-driver Hessian contraction.
The premises are actual coordinate SDE residuals, rather than mesh convergence
or a supplied Itô formula. -/
theorem continuous_vector_ito_C2_fixedTime
    {Ω α ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype α] [DecidableEq α] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (X a : ℝ≥0 → Ω → α → ℝ) (K : α → ι → ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i j, StronglyAdapted ℱ (K i j))
    (hKc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω))
    (hXI : ∀ i S, (fun ω => X S ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K i j) (hKa i j) (hKc i j) S ω)
    (f : (α → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    (fun ω => f (X T ω) - f (X 0 ω)) =ᵐ[P] fun ω =>
      (∑ i, ∑ j, partialIto (hB j) ℱ (hBa j) (hind j)
        X hXa hXc (K i j) (hKa i j) (hKc i j) f hf i T ω) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial f i j (X r.toNNReal ω) *
          ∑ k, K i k r.toNNReal ω * K j k r.toNNReal ω := by
  classical
  let L : α → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial f i (X t ω)
  let W : α → α → ℝ≥0 → Ω → ℝ := fun i j t ω => vectorSecondPartial f i j (X t ω)
  have hLa i : StronglyAdapted ℱ (L i) := fun t =>
    (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hWa i j : StronglyAdapted ℱ (W i j) := fun t =>
    (vectorSecondPartial_continuous f hf i j).comp_stronglyMeasurable (hXa t)
  have hLc i : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) :=
    hXc.mono fun _ hc => (vectorPartial_continuous f hf i).comp hc
  have hWc i j : ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω) :=
    hXc.mono fun _ hc => (vectorSecondPartial_continuous f hf i j).comp hc
  have hXi i : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hXm i t : StronglyMeasurable (fun ω => X t ω i) := (hXi i t).mono (ℱ.le t)
  let S : α → ℕ → Ω → ℝ := fun i n ω => ∑ k ∈ Finset.range (n + 1),
    L i (uniformItoTime T n k) ω *
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i)
  let I := fun i ω => ∑ j, partialIto (hB j) ℱ (hBa j) (hind j)
    X hXa hXc (K i j) (hKa i j) (hKc i j) f hf i T ω
  let D := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), L i r.toNNReal ω * a r.toNNReal ω i
  have hSi i : TendstoInMeasure P (S i) atTop (fun ω => D i ω + I i ω) :=
    continuous_finite_driver_weighted_state_sum_tendstoInMeasure B hB ℱ hBa hind
      (fun t ω => X t ω i) (fun t ω => a t ω i) (L i) (hXi i) (ha i)
      (hLa i) (hLc i) (K i) (hKa i) (hKc i) (hXI i) T
  have hSm i n : StronglyMeasurable (S i n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hLa i _).mono (ℱ.le _)).mul ((hXm i _).sub (hXm i _))
  have hST := LaguerreGeneral.Internal.finite_sum_tendstoInMeasure Finset.univ S
    (fun i ω => D i ω + I i ω) (fun i _ n => (hSm i n).aestronglyMeasurable) (fun i _ => hSi i)
  let Q : α → α → ℕ → Ω → ℝ := fun i j n ω => ∑ k ∈ Finset.range (n + 1),
    W i j (uniformItoTime T n k) ω *
      ((X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
        (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j))
  let Z := fun i j ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    W i j r.toNNReal ω * ∑ k, K i k r.toNNReal ω * K j k r.toNNReal ω
  have hQij i j : TendstoInMeasure P (Q i j) atTop (Z i j) :=
    continuous_finite_driver_weighted_state_covariation_tendstoInMeasure hB ℱ hBa hind
      hcross hjoint (K i) (K j) (hKa i) (hKa j) (hKc i) (hKc j)
      (fun t ω => X t ω i) (fun t ω => X t ω j)
      (fun t ω => a t ω i) (fun t ω => a t ω j) (hXi i) (hXi j)
      (ha i) (ha j) (hXI i) (hXI j) (W i j) (hWa i j) (hWc i j) T
  have hQm i j n : StronglyMeasurable (Q i j n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hWa i j _).mono (ℱ.le _)).mul
      (((hXm i _).sub (hXm i _)).mul ((hXm j _).sub (hXm j _)))
  let QR := fun i n ω => ∑ j, Q i j n ω
  let ZR := fun i ω => ∑ j, Z i j ω
  have hQRm i n : StronglyMeasurable (QR i n) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ => hQm i j n)
  have hQR i : TendstoInMeasure P (QR i) atTop (ZR i) :=
    LaguerreGeneral.Internal.finite_sum_tendstoInMeasure Finset.univ (Q i) (Z i)
      (fun j _ n => (hQm i j n).aestronglyMeasurable) (fun j _ => hQij i j)
  have hQT := LaguerreGeneral.Internal.finite_sum_tendstoInMeasure Finset.univ QR ZR
    (fun i _ n => (hQRm i n).aestronglyMeasurable) (fun i _ => hQR i)
  let UQ := fun i n ω => ∑ k ∈ Finset.range (n + 1),
    (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2
  let V := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ k, K i k r.toNNReal ω ^ 2
  have hUQi i : TendstoInMeasure P (UQ i) atTop (V i) := by
    simpa only [UQ, V, pow_two] using
      continuous_finite_driver_state_covariation_tendstoInMeasure hB ℱ hBa hind hcross hjoint
        (K i) (K i) (hKa i) (hKa i) (hKc i) (hKc i)
        (fun t ω => X t ω i) (fun t ω => X t ω i)
        (fun t ω => a t ω i) (fun t ω => a t ω i) (hXi i) (hXi i)
        (ha i) (ha i) (hXI i) (hXI i) T
  have hUQm i n : StronglyMeasurable (UQ i n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hXm i _).sub (hXm i _)).pow 2
  have hFull := LaguerreGeneral.Internal.finite_sum_tendstoInMeasure Finset.univ UQ V
    (fun i _ n => (hUQm i n).aestronglyMeasurable) (fun i _ => hUQi i)
  have hRT := vector_taylor_remainder_tendstoInMeasure X
    (fun t => (hXa t).mono (ℱ.le t)) hXc f hf T (fun ω => ∑ i, V i ω)
    (by
      have he : (fun n ω => ∑ i, UQ i n ω) =
          (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
            (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) := by
        funext n ω
        exact Finset.sum_comm
      rw [← he]
      exact hFull)
  obtain ⟨φ, hφ, hSa⟩ := hST.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQT.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hRa⟩ := (hRT.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let ns := (φ ∘ ψ) ∘ χ
  filter_upwards [hSa, hQa, hRa] with ω hSω hQω hRω
  have hS' := hSω.comp (hψ.comp hχ).tendsto_atTop
  have hQ' := hQω.comp hχ.tendsto_atTop
  have heq n : f (X T ω) - f (X 0 ω) = (∑ i, S i n ω) +
      (1 / 2 : ℝ) * (∑ i, QR i n ω) +
        vectorTaylorSum f (fun k => X (uniformItoTime T n k) ω) (n + 1) := by
    have ht := finite_vector_taylor_mesh_identity f (fun k => X (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at ht
    have hs : (∑ k ∈ Finset.range (n + 1), ∑ i,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          fderiv ℝ f (X (uniformItoTime T n k) ω) (Pi.single i 1)) = ∑ i, S i n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [S, L, vectorPartial]
      ring
    have hq : (∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j) *
            fderiv ℝ (fderiv ℝ f) (X (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1)) =
        ∑ i, QR i n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [Q, W, vectorSecondPartial]
      ring
    rw [hs, hq] at ht
    exact ht
  have hlim := (hS'.add (hQ'.const_mul (1 / 2 : ℝ))).add hRω
  have hc : Tendsto (fun _ : ℕ => f (X T ω) - f (X 0 ω)) atTop
      (nhds ((∑ i, I i ω) + (∑ i, D i ω) + (1 / 2 : ℝ) * ∑ i, ZR i ω)) := by
    have h := hlim.congr' (Eventually.of_forall fun n => (heq (ns n)).symm)
    simpa only [add_zero, Finset.sum_add_distrib, add_comm (∑ i, D i ω) (∑ i, I i ω)] using h
  exact tendsto_nhds_unique tendsto_const_nhds hc

end MatrixBougerol.GeneralContinuousVectorIto
