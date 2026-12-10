module
public import InterlacingDiffusions.Stochastic.TimeDependentItoFiniteVariationContinuous
public import InterlacingDiffusions.Reflection.BoundaryIntegral

/-! The actual martingale version of a bounded time-dependent Neumann test applied to
reflected semimartingale data. This constructs its martingale from canonical Itô integrals.
It does not assert adaptation of an arbitrary almost-surely equal expression,
existence of reflected process data, or uniqueness/identification of its law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual backward differential expression, with diagonal covariance Kᵢ². -/
def timeSpaceGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (a K : ι → ℝ)
    (z : (Unit ⊕ ι) → ℝ) : ℝ :=
  vectorPartial F (Sum.inl ()) z +
    (∑ i, vectorPartial F (Sum.inr i) z * a i) +
    (1 / 2 : ℝ) * ∑ i, vectorSecondPartial F (Sum.inr i) (Sum.inr i) z * K i ^ 2

set_option backward.isDefEq.respectTransparency false in
private theorem integral_timeSpaceGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F)
    (V : ℝ≥0 → (Unit ⊕ ι) → ℝ) (hV : Continuous V)
    (a K : ℝ≥0 → ι → ℝ)
    (ha : ∀ i s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal i) volume s t)
    (hK : ∀ i, Continuous (fun t => K t i)) (T : ℝ≥0) :
    IntegrableOn (fun r : ℝ => timeSpaceGenerator F (a r.toNNReal) (K r.toNNReal) (V r.toNNReal)) (Ioc 0 (T : ℝ)) volume ∧
    (∫ r in Ioc (0 : ℝ) (T : ℝ), timeSpaceGenerator F (a r.toNNReal) (K r.toNNReal) (V r.toNNReal)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inl ()) (V r.toNNReal)) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inr i) (V r.toNNReal) * a r.toNNReal i) +
      (1 / 2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial F (Sum.inr i) (Sum.inr i) (V r.toNNReal) * K r.toNNReal i ^ 2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let D : ℝ → ℝ := fun r => vectorPartial F (Sum.inl ()) (V r.toNNReal)
  let A : ι → ℝ → ℝ := fun i r => vectorPartial F (Sum.inr i) (V r.toNNReal) * a r.toNNReal i
  let Q : ι → ℝ → ℝ := fun i r => vectorSecondPartial F (Sum.inr i) (Sum.inr i) (V r.toNNReal) * K r.toNNReal i ^ 2
  have hD : Integrable D μ :=
    ((((vectorPartial_continuous F hF (Sum.inl ())).comp hV).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA (i) : Integrable (A i) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    exact (ha i 0 T).continuousOn_mul
      ((((vectorPartial_continuous F hF (Sum.inr i)).comp hV).comp continuous_real_toNNReal).continuousOn)
  have hQ (i) : Integrable (Q i) μ :=
    (((((vectorSecondPartial_continuous F hF (Sum.inr i) (Sum.inr i)).comp hV).mul ((hK i).pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hAs := integrable_finsetSum Finset.univ (fun i _ => hA i)
  have hQs := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  refine ⟨(hD.add hAs).add (hQs.const_mul (1 / 2 : ℝ)), ?_⟩
  change (∫ r, (D r + ∑ i, A i r) + (1 / 2 : ℝ) * ∑ i, Q i r ∂μ) = _
  have ho := integral_add (hD.add hAs) (hQs.const_mul (1 / 2 : ℝ))
  have hi := integral_add hD hAs
  simp only [Pi.add_apply] at ho hi
  rw [ho, hi, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hA i),
    integral_finsetSum Finset.univ (fun i _ => hQ i)]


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
time-dependent Neumann test. All reflection integrals are the original Stieltjes integrals. -/
theorem timeDependent_reflected_neumann_test_martingale {Ω ι : Type*}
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
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial F i (timeSpaceState X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial F i j (timeSpaceState X t ω)‖ ≤ (C₂ : ℝ))
    (l r : ℝ≥0 → Ω → ι → ℝ)
    (hcL : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL i ω).measure, X t ω i = l t ω i)
    (hcU : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU i ω).measure, X t ω i = r t ω i)
    (hnL : ∀ᵐ ω ∂P, ∀ t i, X t ω i = l t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t i, X t ω i = r t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ T, F (timeSpaceState X T ω) - F (timeSpaceState X 0 ω) = M T ω +
        (∫ s in Ioc (0 : ℝ) (T : ℝ),
          vectorPartial F (Sum.inl ()) (timeSpaceState X s.toNNReal ω)) +
        (∑ i, ∫ s in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inr i) (timeSpaceState X s.toNNReal ω) * a s.toNNReal ω i) +
        (1 / 2 : ℝ) * (∑ i, ∫ s in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X s.toNNReal ω) * K s.toNNReal ω i ^ 2) := by
  classical
  obtain ⟨I, hI, hformula⟩ := timeDependent_ito_C2_bounded_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint X a K hXa hXc ha hKa hKc C hKb
    kL kU hkL hkU hkL0 hkU0 hRa hXI F hF C₁ C₂ h₁ h₂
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
        vectorPartial F (Sum.inr i) (timeSpaceState X t ω) ∂(kL i ω).measure) = 0 :=
      Reflection.integral_Icc_eq_zero_of_contact _ (fun t => X t ω i)
        (fun t => l t ω i) (fun t => vectorPartial F (Sum.inr i) (timeSpaceState X t ω))
        (hcLω i) (fun t ht => hnLω t i ht) 0 T
    have hU (i) : (∫ t in Icc (0 : ℝ≥0) T,
        vectorPartial F (Sum.inr i) (timeSpaceState X t ω) ∂(kU i ω).measure) = 0 :=
      Reflection.integral_Icc_eq_zero_of_contact _ (fun t => X t ω i)
        (fun t => r t ω i) (fun t => vectorPartial F (Sum.inr i) (timeSpaceState X t ω))
        (hcUω i) (fun t ht => hnUω t i ht) 0 T
    simpa only [hL, hU, sub_self, Finset.sum_const_zero, add_zero, M] using hF T

/-- Backward Neumann tests have a continuous adapted true L² martingale version
for their increments. The backward equation is the actual differential expression
along the supplied state; integrability and cancellation are derived. -/
theorem timeDependent_reflected_backward_neumann_martingale {Ω ι : Type*}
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
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial F i (timeSpaceState X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial F i j (timeSpaceState X t ω)‖ ≤ (C₂ : ℝ))
    (l r : ℝ≥0 → Ω → ι → ℝ)
    (hcL : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL i ω).measure, X t ω i = l t ω i)
    (hcU : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU i ω).measure, X t ω i = r t ω i)
    (hnL : ∀ᵐ ω ∂P, ∀ t i, X t ω i = l t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t i, X t ω i = r t ω i → vectorPartial F (Sum.inr i) (timeSpaceState X t ω) = 0)
    (hgen : ∀ᵐ ω ∂P, ∀ t, timeSpaceGenerator F (a t ω) (K t ω) (timeSpaceState X t ω) = 0) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ T, F (timeSpaceState X T ω) - F (timeSpaceState X 0 ω) = M T ω := by
  classical
  obtain ⟨M, hMa, hMm, hMc, hM2, hformula⟩ :=
    timeDependent_reflected_neumann_test_martingale B hB ℱ hBa hind hcross hjoint
      X a K hXa hXc ha hKa hKc C hKb kL kU hkL hkU hkL0 hkU0 hRa hXI
      F hF C₁ C₂ h₁ h₂ l r hcL hcU hnL hnU
  refine ⟨M, hMa, hMm, hMc, hM2, ?_⟩
  filter_upwards [hformula, hXc, ae_all_iff.mpr ha, ae_all_iff.mpr hKc, hgen]
    with ω hformulaω hXω haω hKω hgenω
  intro T
  obtain ⟨_, hint⟩ := integral_timeSpaceGenerator F hF (fun t => timeSpaceState X t ω)
    (timeSpaceState_continuous X ω hXω) (fun t => a t ω) (fun t => K t ω) haω hKω T
  have hz : (∫ s in Ioc (0 : ℝ) (T : ℝ),
      timeSpaceGenerator F (a s.toNNReal ω) (K s.toNNReal ω)
        (timeSpaceState X s.toNNReal ω)) = 0 := by
    simp only [hgenω, integral_zero]
  have hcancel := hint.symm.trans hz
  linarith only [hformulaω T, hcancel]

end InterlacingDiffusions.Stochastic
