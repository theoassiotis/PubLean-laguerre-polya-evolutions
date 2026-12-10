module
public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariationContinuous
public import InterlacingDiffusions.Reflection.BoundaryIntegral

/-! The actual martingale version of a bounded Neumann test applied to reflected
semimartingale data. This constructs its martingale from canonical Itô integrals.
It does not assert adaptation of an arbitrary almost-surely equal expression,
existence of reflected process data, or uniqueness/identification of its law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

private theorem martingale_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype ι] (ℱ : Filtration ℝ≥0 mΩ) (I : ι → ℝ≥0 → Ω → ℝ)
    (hi : ∀ i, Martingale (I i) ℱ P) :
    Martingale (fun t ω => ∑ i, I i t ω) ℱ P := by
  have hsum : ∀ s : Finset ι, Martingale (∑ i ∈ s, I i) ℱ P := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using martingale_zero ℝ ℱ P
    | cons i s hn ih => simpa only [Finset.sum_cons] using (hi i).add ih
  convert hsum Finset.univ using 1
  ext t ω
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A genuine adapted continuous L² martingale version of the compensated
Neumann test. All reflection integrals are the original Stieltjes integrals. -/
theorem reflected_neumann_test_martingale {Ω ι : Type*}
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
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ))
    (l r : ℝ≥0 → Ω → ι → ℝ)
    (hcL : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL i ω).measure, X t ω i = l t ω i)
    (hcU : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU i ω).measure, X t ω i = r t ω i)
    (hnL : ∀ᵐ ω ∂P, ∀ t i, X t ω i = l t ω i → vectorPartial f i (X t ω) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t i, X t ω i = r t ω i → vectorPartial f i (X t ω) = 0) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω) - f (X 0 ω) = M T ω +
        (∑ i, ∫ s in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X s.toNNReal ω) * a s.toNNReal ω i) +
        (1 / 2 : ℝ) * (∑ i, ∫ s in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i i (X s.toNNReal ω) * K s.toNNReal ω i ^ 2) := by
  classical
  obtain ⟨I, hI, hformula⟩ := vector_ito_C2_bounded_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint X a K hXa hXc ha hKa hKc C hKb
    kL kU hkL hkU hkL0 hkU0 hRa hXI f hf C₁ C₂ h₁ h₂
  let M : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i, I i t ω
  have hMm : Martingale M ℱ P := martingale_sum ℱ I (fun i => (hI i).2.1)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hI i).2.2.1)] with ω hω
    exact continuous_finsetSum _ (fun i _ => hω i)
  refine ⟨M, hMm.stronglyAdapted, hMm, hMc, ?_, ?_⟩
  · intro t
    exact memLp_finsetSum _ (fun i _ => (hI i).2.2.2.1 t)
  · filter_upwards [hformula, ae_all_iff.mpr hcL, ae_all_iff.mpr hcU, hnL, hnU]
      with ω hF hcLω hcUω hnLω hnUω
    intro T
    have hL (i) : (∫ t in Icc (0 : ℝ≥0) T,
        vectorPartial f i (X t ω) ∂(kL i ω).measure) = 0 :=
      Reflection.integral_Icc_eq_zero_of_contact _ (fun t => X t ω i)
        (fun t => l t ω i) (fun t => vectorPartial f i (X t ω))
        (hcLω i) (fun t ht => hnLω t i ht) 0 T
    have hU (i) : (∫ t in Icc (0 : ℝ≥0) T,
        vectorPartial f i (X t ω) ∂(kU i ω).measure) = 0 :=
      Reflection.integral_Icc_eq_zero_of_contact _ (fun t => X t ω i)
        (fun t => r t ω i) (fun t => vectorPartial f i (X t ω))
        (hcUω i) (fun t ht => hnUω t i ht) 0 T
    simpa only [hL, hU, sub_self, Finset.sum_const_zero, add_zero, M] using hF T

end InterlacingDiffusions.Stochastic
