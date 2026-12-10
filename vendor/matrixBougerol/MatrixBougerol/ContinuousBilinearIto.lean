module

public import MatrixBougerol.ContinuousFiniteDriverItoProduct
public import MatrixBougerol.ContinuousLocalItoLinearity
public import MatrixBougerol.FiniteBilinearIto

/-!
Finite bilinear Itô calculus without state, coefficient, energy or moment
bounds. All stochastic terms are actual canonical continuous local integrals.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.FiniteBilinearIto
open MatrixBougerol.FiniteLinearItoAssembly MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.ContinuousFiniteDriverItoProduct MatrixBougerol.LocalFiniteDriverItoSums

namespace MatrixBougerol.ContinuousBilinearIto

lemma bilinearLeftDiffusion_adapted {α β ι Ω : Type*} [Fintype α] [Fintype β]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (c : α → β → ℝ)
    (X : α → ℝ≥0 → Ω → ℝ) (H : β → ι → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (X i)) (hHa : ∀ k j, StronglyAdapted ℱ (H k j)) (j : ι) :
    StronglyAdapted ℱ (bilinearLeftDiffusion c X H j) :=
  finiteLinearProcess_adapted ℱ (fun p : α × β => c p.1 p.2)
    (fun p t ω => X p.1 t ω * H p.2 j t ω) (fun p t => (hXa p.1 t).mul (hHa p.2 j t))

lemma bilinearRightDiffusion_adapted {α β ι Ω : Type*} [Fintype α] [Fintype β]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (c : α → β → ℝ)
    (Y : β → ℝ≥0 → Ω → ℝ) (K : α → ι → ℝ≥0 → Ω → ℝ)
    (hYa : ∀ k, StronglyAdapted ℱ (Y k)) (hKa : ∀ i j, StronglyAdapted ℱ (K i j)) (j : ι) :
    StronglyAdapted ℱ (bilinearRightDiffusion c Y K j) :=
  finiteLinearProcess_adapted ℱ (fun p : α × β => c p.1 p.2)
    (fun p t ω => Y p.2 t ω * K p.1 j t ω) (fun p t => (hYa p.2 t).mul (hKa p.1 j t))

lemma bilinearLeftDiffusion_continuous {α β ι Ω : Type*} [Fintype α] [Fintype β]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (c : α → β → ℝ)
    (X : α → ℝ≥0 → Ω → ℝ) (H : β → ι → ℝ≥0 → Ω → ℝ)
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    (hHc : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t => H k j t ω)) (j : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => bilinearLeftDiffusion c X H j t ω) := by
  apply finiteLinearProcess_continuous (fun p : α × β => c p.1 p.2)
  intro p
  filter_upwards [hXc p.1, hHc p.2 j] with ω hx hh
  exact hx.mul hh

lemma bilinearRightDiffusion_continuous {α β ι Ω : Type*} [Fintype α] [Fintype β]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (c : α → β → ℝ)
    (Y : β → ℝ≥0 → Ω → ℝ) (K : α → ι → ℝ≥0 → Ω → ℝ)
    (hYc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Y k t ω))
    (hKc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω)) (j : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => bilinearRightDiffusion c Y K j t ω) := by
  apply finiteLinearProcess_continuous (fun p : α × β => c p.1 p.2)
  intro p
  filter_upwards [hYc p.2, hKc p.1 j] with ω hy hk
  exact hy.mul hk

set_option backward.isDefEq.respectTransparency false in
theorem continuous_finite_bilinear_ito
    {Ω α β ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype α] [Fintype β] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (c : α → β → ℝ) (X a : α → ℝ≥0 → Ω → ℝ) (Y b : β → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (X i)) (hYa : ∀ k, StronglyAdapted ℱ (Y k))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    (hYc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Y k t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a i r.toNNReal ω) volume s t)
    (hb : ∀ k, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b k r.toNNReal ω) volume s t)
    (K : α → ι → ℝ≥0 → Ω → ℝ) (H : β → ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ i j, StronglyAdapted ℱ (K i j)) (hHa : ∀ k j, StronglyAdapted ℱ (H k j))
    (hKc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω))
    (hHc : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t => H k j t ω))
    (hXI : ∀ i S, (fun ω => X i S ω - X i 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a i r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K i j) (hKa i j) (hKc i j) S ω)
    (hYJ : ∀ k S, (fun ω => Y k S ω - Y k 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b k r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H k j) (hHa k j) (hHc k j) S ω) :
    ∀ᵐ ω ∂P, ∀ T,
      bilinearProcess c X Y T ω - bilinearProcess c X Y 0 ω =
        (∫ r in Ioc (0 : ℝ) (T : ℝ), bilinearDrift c X a Y b K H r.toNNReal ω) +
        (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (bilinearLeftDiffusion c X H j)
          (bilinearLeftDiffusion_adapted ℱ c X H hXa hHa j)
          (bilinearLeftDiffusion_continuous c X H hXc hHc j) T ω) +
        ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (bilinearRightDiffusion c Y K j)
          (bilinearRightDiffusion_adapted ℱ c Y K hYa hKa j)
          (bilinearRightDiffusion_continuous c Y K hYc hKc j) T ω := by
  classical
  let cp := fun p : α × β => c p.1 p.2
  have hpair (p : α × β) := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    (X p.1) (Y p.2) (a p.1) (b p.2) (hXa p.1) (hYa p.2) (hXc p.1) (hYc p.2)
    (ha p.1) (hb p.2) (K p.1) (H p.2) (hKa p.1) (hHa p.2) (hKc p.1) (hHc p.2)
    (hXI p.1) (hYJ p.2)
  have hPlin (j) := continuousLocalIto_finite_linear (hB j) ℱ (hBa j) (hind j) cp
    (fun p t ω => X p.1 t ω * H p.2 j t ω)
    (fun p t => (hXa p.1 t).mul (hHa p.2 j t))
    (fun p => ((hXc p.1).and (hHc p.2 j)).mono fun _ h => h.1.mul h.2)
  have hQlin (j) := continuousLocalIto_finite_linear (hB j) ℱ (hBa j) (hind j) cp
    (fun p t ω => Y p.2 t ω * K p.1 j t ω)
    (fun p t => (hYa p.2 t).mul (hKa p.1 j t))
    (fun p => ((hYc p.2).and (hKc p.1 j)).mono fun _ h => h.1.mul h.2)
  filter_upwards [ae_all_iff.mpr hpair, ae_all_iff.mpr hPlin, ae_all_iff.mpr hQlin,
    ae_all_iff.mpr ha, ae_all_iff.mpr hb, ae_all_iff.mpr hXc, ae_all_iff.mpr hYc,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hKc i)),
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (hHc k))]
    with ω heq hp hq haω hbω hx hy hk hh
  intro T
  let d := fun (p : α × β) (r : ℝ) => X p.1 r.toNNReal ω * b p.2 r.toNNReal ω +
    Y p.2 r.toNNReal ω * a p.1 r.toNNReal ω +
      ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω
  have hdint (p : α × β) : IntegrableOn (d p) (Ioc (0 : ℝ) (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    have h₁ := (hbω p.2 0 T).continuousOn_mul
      ((hx p.1).comp continuous_real_toNNReal).continuousOn
    have h₂ := (haω p.1 0 T).continuousOn_mul
      ((hy p.2).comp continuous_real_toNNReal).continuousOn
    have hc : Continuous (fun r : ℝ => ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω) :=
      continuous_finsetSum _ (fun j _ => ((hk p.1 j).comp continuous_real_toNNReal).mul
        ((hh p.2 j).comp continuous_real_toNNReal))
    exact (h₁.add h₂).add (hc.intervalIntegrable 0 T)
  have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ), bilinearDrift c X a Y b K H r.toNNReal ω) =
      ∑ p, cp p * ∫ r in Ioc (0 : ℝ) (T : ℝ), d p r := by
    change (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ p, cp p * d p r) = _
    rw [integral_finsetSum Finset.univ (fun p _ => (hdint p).const_mul (cp p))]
    simp only [integral_const_mul]
  have hPs : (∑ p, cp p * ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j)
      (X p.1) (H p.2 j) (hXa p.1) (hHa p.2 j) (hXc p.1) (hHc p.2 j) T ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (bilinearLeftDiffusion c X H j)
        (bilinearLeftDiffusion_adapted ℱ c X H hXa hHa j)
        (bilinearLeftDiffusion_continuous c X H hXc hHc j) T ω := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    exact (hp j T).symm
  have hQs : (∑ p, cp p * ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j)
      (Y p.2) (K p.1 j) (hYa p.2) (hKa p.1 j) (hYc p.2) (hKc p.1 j) T ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (bilinearRightDiffusion c Y K j)
        (bilinearRightDiffusion_adapted ℱ c Y K hYa hKa j)
        (bilinearRightDiffusion_continuous c Y K hYc hKc j) T ω := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    exact (hq j T).symm
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (α × β))) rfl
    (fun p _ => congrArg (fun x : ℝ => cp p * x) (heq p T))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [hPs, hQs] at hsum
  rw [hint]
  exact hsum

end MatrixBougerol.ContinuousBilinearIto
