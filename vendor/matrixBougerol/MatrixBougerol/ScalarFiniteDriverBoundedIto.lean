module

public import MatrixBougerol.ScalarRotationIto

/-! A genuine bounded finite-driver scalar C² formula with arbitrary drift. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteDriverVectorIto MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ScalarRotationIto

namespace MatrixBougerol.ScalarFiniteDriverBoundedIto

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
  (U a : ℝ≥0 → Ω → ℝ)
  (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
  (hUa : StronglyAdapted ℱ U)
  (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
  (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
  (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (C : α → ℝ≥0)
  (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
  (hUI : ∀ T, (fun ω => U T ω - U 0 ω - ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
    continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)

include ha hUa hUc hKa hKc C hKb hUI hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
/-- The actual scalar formula, including canonical transformed integrals. -/
theorem bounded_finite_driver_scalar_ito_C2 (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (D E : ℝ≥0) (hd : ∀ x, ‖dg x‖ ≤ (D : ℝ)) (he : ∀ x, ‖ddg x‖ ≤ (E : ℝ)) :
    ∃ ha : ∀ j, StronglyAdapted ℱ (fun t ω => dg (U t ω) * K j t ω),
    ∃ hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => dg (U t ω) * K j t ω),
    ∀ᵐ ω ∂P, ∀ T, g (U T ω) - g (U 0 ω) =
      (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => dg (U t ω) * K j t ω) (ha j) (hc j) T ω) +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), dg (U r.toNNReal ω) * a r.toNNReal ω) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ddg (U r.toNNReal ω) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω := by
  let X : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => U t ω
  let av : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => a t ω
  let I := fun (_ : Unit) j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hXa : StronglyAdapted ℱ X := fun t =>
    (show Continuous (fun x : ℝ => fun _ : Unit => x) from continuous_pi fun _ => continuous_id)
      |>.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hUc.mono fun _ h => continuous_pi (fun _ => h)
  have hI (_i : Unit) j T : ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K j) T ∧
      I _i j T =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G := by
    have hp := horizonIntegrand_memLp_two ℱ (K j) (hKa j) (hKc j) (C j) T (hKb j)
    exact ⟨continuousPredictableL2Input ℱ (K j) (hKa j) (hKc j) T hp,
      continuousPredictableL2Input_coeFn ℱ (K j) (hKa j) (hKc j) T hp,
      continuousLocalIto_terminal_of_memLp (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T hp⟩
  have hXI i S : (fun ω => X S ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), av r.toNNReal ω i) =ᵐ[P] fun ω => ∑ j, I i j S ω := by
    simpa only [X, av, I] using hUI S
  obtain ⟨J, hJ, hformula⟩ := bounded_finite_driver_vector_ito_C2 B hB ℱ hBa hind hcross hjoint
    X av hXa hXc (fun _ => ha)
    (fun (_ : Unit) => K) (fun _ => hKa) (fun _ => hKc) (fun _ => C) (fun _ => hKb) I hI hXI
    (fun x : Unit → ℝ => g (x ())) (hgc.comp (by fun_prop)) D E
    (Eventually.of_forall fun _ t i => by cases i; simpa only [scalarLift_partial g dg hg] using hd (U t _))
    (Eventually.of_forall fun _ t i j => by cases i; cases j; simpa only [scalarLift_secondPartial g dg ddg hg hdg] using he (U t _))
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt
  have hLa j : StronglyAdapted ℱ (fun t ω => dg (U t ω) * K j t ω) :=
    fun t => (hdgc.comp_stronglyMeasurable (hUa t)).mul (hKa j t)
  have hLc j : ∀ᵐ ω ∂P, Continuous (fun t => dg (U t ω) * K j t ω) := by
    filter_upwards [hUc, hKc j] with ω hu hk
    exact (hdgc.comp hu).mul hk
  have hLb j : ∀ᵐ ω ∂P, ∀ t, ‖dg (U t ω) * K j t ω‖ ≤ ((D * C j : ℝ≥0) : ℝ) := by
    filter_upwards [hKb j] with ω hk
    intro t
    simpa only [norm_mul, NNReal.coe_mul] using
      mul_le_mul (hd _) (hk t) (norm_nonneg _) D.coe_nonneg
  have hJI j T : ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => dg (U t ω) * K j t ω) T ∧
      J () j T =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G := by
    simpa only [scalarLift_partial g dg hg, X] using (hJ () j).2.2.2.2 T
  have hloc j := continuousLocalIto_prefix_bounded_agreement (hB j) ℱ (hBa j) (hind j)
    (fun t ω => dg (U t ω) * K j t ω) (hLa j) (hLc j)
    (fun t ω => dg (U t ω) * K j t ω) (hLa j) (hLc j) (D * C j) (hLb j)
    (J () j) (hJ () j).2.2.1 (hJI j)
  refine ⟨hLa, hLc, ?_⟩
  filter_upwards [hformula, ae_all_iff.mpr hloc] with ω hf hl
  intro T
  have h := hf T
  simp only [Fintype.sum_unique, X, av,
    scalarLift_partial g dg hg, scalarLift_secondPartial g dg ddg hg hdg] at h
  rw [show (∑ j, J () j T ω) = ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
      (fun t ω => dg (U t ω) * K j t ω) (hLa j) (hLc j) T ω from
    Finset.sum_congr rfl (fun j _ => (hl j T (fun _ _ => rfl) T le_rfl).symm)] at h
  exact h

end MatrixBougerol.ScalarFiniteDriverBoundedIto
