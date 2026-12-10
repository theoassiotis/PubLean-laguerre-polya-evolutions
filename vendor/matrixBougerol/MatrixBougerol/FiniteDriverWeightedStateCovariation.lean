module

public import MatrixBougerol.FiniteDriverStateCovariation

/-!
Actual weighted finite-driver state covariation with a continuous bounded
weight. The compensated stochastic limit and the pathwise Riemann-sum limit
are both proved by consumed dependencies.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.FiniteDriverStateCovariation

namespace MatrixBougerol.FiniteDriverWeightedStateCovariation

lemma bounded_finite_driver_weighted_state_covariation_tendstoInMeasure
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (hHa : ∀ j, StronglyAdapted ℱ (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω)) (CK CH : ι → ℝ≥0)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (CK j : ℝ))
    (hHb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖H j t ω‖ ≤ (CH j : ℝ))
    (M N : ι → ℝ≥0 → Ω → ℝ)
    (hMI : ∀ j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K j) S ∧
        M j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hNI : ∀ j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H j) S ∧
        N j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (X Y a b : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hXM : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, M j S ω)
    (hYN : ∀ S, (fun ω => Y S ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, N j S ω)
    (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (CF : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (CF : ℝ)) (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1), F (uniformItoTime T n i) ω *
        ((X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
          (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω))) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        F r.toNNReal ω * ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) := by
  let E := fun n ω => ∑ i ∈ Finset.range (n + 1), F (uniformItoTime T n i) ω *
    ((X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
      (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω) -
        (∑ j, K j (uniformItoTime T n i) ω * H j (uniformItoTime T n i) ω) *
          ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i))
  let Q := fun n => uniformTimeWeightSum (fun t ω => F t ω * ∑ j, K j t ω * H j t ω) T n
  let R := fun n ω => ∑ i ∈ Finset.range (n + 1), F (uniformItoTime T n i) ω *
    ((X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
      (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω))
  have hE : TendstoInMeasure P E atTop (fun _ => 0) :=
    bounded_finite_driver_weighted_state_covariation_error_tendstoInMeasure
      hB ℱ hBa hind hcross hjoint K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI
      X Y a b hXa hYa ha hb hXM hYN T (fun n i => F (uniformItoTime T n i))
      (fun _ _ => hFa _) CF (fun _ _ => hFb.mono fun _ h => h _)
  have hQ : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop
      (nhds (∫ r in Ioc (0 : ℝ) (T : ℝ),
        F r.toNNReal ω * ∑ j, K j r.toNNReal ω * H j r.toNNReal ω)) := by
    apply uniformTimeWeightSum_tendsto_ae
    filter_upwards [hFc, ae_all_iff.mpr hKc, ae_all_iff.mpr hHc] with ω hf hk hh
    exact hf.mul (continuous_finsetSum _ fun j _ => (hk j).mul (hh j))
  have hR (n) : AEStronglyMeasurable (R n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    exact ((hFa _).mono (ℱ.le _)).aestronglyMeasurable.mul
      ((((hXa _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hXa _).mono (ℱ.le _)).aestronglyMeasurable).mul
        (((hYa _).mono (ℱ.le _)).aestronglyMeasurable.sub
          ((hYa _).mono (ℱ.le _)).aestronglyMeasurable))
  have hEq (n) (ω : Ω) : E n ω + Q n ω = R n ω := by
    dsimp only [E, Q, R, uniformTimeWeightSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  apply (exists_seq_tendstoInMeasure_atTop_iff hR).mpr
  intro ns hns
  obtain ⟨φ, hφ, hEa⟩ := (hE.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hEa, hQ] with ω he hq
  simpa only [Function.comp_def, hEq, zero_add] using
    he.add (hq.comp (hns.comp hφ).tendsto_atTop)

end MatrixBougerol.FiniteDriverWeightedStateCovariation
