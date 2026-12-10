module

public import MatrixBougerol.ContinuousFiniteDriverStateCovariation
public import MatrixBougerol.JointInMeasureConvergence

/-! Actual finite bilinear state-covariation limits, with no state, diffusion,
weight, or moment bounds. This assembles genuine canonical scalar residuals;
it does not assume a bracket or a mesh limit. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousFiniteDriverStateCovariation
open MatrixBougerol.JointInMeasureConvergence

namespace MatrixBougerol.ContinuousFiniteBilinearCovariation

set_option backward.isDefEq.respectTransparency false in
theorem continuous_finite_bilinear_covariation_tendstoInMeasure
    {Ω α β ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype α] [Fintype β] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (c : α → β → ℝ) (X a : α → ℝ≥0 → Ω → ℝ) (Y b : β → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (X i)) (hYa : ∀ k, StronglyAdapted ℱ (Y k))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a i r.toNNReal ω) volume s t)
    (hb : ∀ k, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b k r.toNNReal ω) volume s t)
    (K : α → ι → ℝ≥0 → Ω → ℝ) (H : β → ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ i j, StronglyAdapted ℱ (K i j)) (hHa : ∀ k j, StronglyAdapted ℱ (H k j))
    (hKc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω))
    (hHc : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t => H k j t ω))
    (hXI : ∀ i S, (fun ω => X i S ω - X i 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a i r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K i j) (hKa i j) (hKc i j) S ω)
    (hYI : ∀ k S, (fun ω => Y k S ω - Y k 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b k r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H k j) (hHa k j) (hHc k j) S ω)
    (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ p : α × β, c p.1 p.2 *
        ((X p.1 (uniformItoTime T n (k + 1)) ω - X p.1 (uniformItoTime T n k) ω) *
          (Y p.2 (uniformItoTime T n (k + 1)) ω - Y p.2 (uniformItoTime T n k) ω))) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ p : α × β,
        c p.1 p.2 * ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω) := by
  classical
  let S := fun (p : α × β) n ω => ∑ k ∈ Finset.range (n + 1),
    (X p.1 (uniformItoTime T n (k + 1)) ω - X p.1 (uniformItoTime T n k) ω) *
      (Y p.2 (uniformItoTime T n (k + 1)) ω - Y p.2 (uniformItoTime T n k) ω)
  let L := fun (p : α × β) ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω
  have hSm p n : AEStronglyMeasurable (S p n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact (((hXa p.1 _).mono (ℱ.le _)).aestronglyMeasurable.sub
      ((hXa p.1 _).mono (ℱ.le _)).aestronglyMeasurable).mul
      (((hYa p.2 _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hYa p.2 _).mono (ℱ.le _)).aestronglyMeasurable)
  have hS p : TendstoInMeasure P (S p) atTop (L p) :=
    continuous_finite_driver_state_covariation_tendstoInMeasure hB ℱ hBa hind hcross hjoint
      (K p.1) (H p.2) (hKa p.1) (hHa p.2) (hKc p.1) (hHc p.2)
      (X p.1) (Y p.2) (a p.1) (b p.2) (hXa p.1) (hYa p.2) (ha p.1) (hb p.2)
      (hXI p.1) (hYI p.2) T
  have hscaled p := continuous_comp_tendstoInMeasure (S p) (L p) (hSm p) (hS p)
    (fun x : ℝ => c p.1 p.2 * x) (continuous_const.mul continuous_id)
  have h := JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun p n ω => c p.1 p.2 * S p n ω) (fun p ω => c p.1 p.2 * L p ω)
    (fun p _ n => (hSm p n).const_mul _) (fun p _ => hscaled p)
  have hmesh n ω : (∑ p : α × β, c p.1 p.2 * S p n ω) =
      ∑ k ∈ Finset.range (n + 1), ∑ p : α × β, c p.1 p.2 *
        ((X p.1 (uniformItoTime T n (k + 1)) ω - X p.1 (uniformItoTime T n k) ω) *
          (Y p.2 (uniformItoTime T n (k + 1)) ω - Y p.2 (uniformItoTime T n k) ω)) := by
    simp only [S, Finset.mul_sum]
    exact Finset.sum_comm
  have hlimit : (fun ω => ∑ p : α × β, c p.1 p.2 * L p ω) =ᵐ[P]
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ p : α × β,
        c p.1 p.2 * ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hKc i),
      ae_all_iff.mpr fun k => ae_all_iff.mpr (hHc k)] with ω hk hh
    have hi (p : α × β) : IntegrableOn
        (fun r : ℝ => ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω) (Ioc 0 (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        (((continuous_finsetSum _ fun j _ => (hk p.1 j).mul (hh p.2 j)).comp
          continuous_real_toNNReal).intervalIntegrable 0 T)
    rw [integral_finsetSum _ (fun p _ => (hi p).const_mul _)]
    apply Finset.sum_congr rfl
    intro p _
    exact (integral_const_mul _ _).symm
  exact TendstoInMeasure.congr (fun n => Eventually.of_forall fun ω => hmesh n ω) hlimit h

end MatrixBougerol.ContinuousFiniteBilinearCovariation
