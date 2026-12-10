module

public import MatrixBougerol.LinearQuadraticLiftSDE

/-! The genuine homogeneous linear extension by an integrated linear
functional of a linear state. The lower block may depend on the upper
block without depending on itself. This is an actual canonical SDE adapter,
not a prescribed moment or stochastic-convergence hypothesis. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.LinearQuadraticLift

namespace MatrixBougerol.ForcingPolynomialMoments

variable {η ι α Ω : Type*} [Fintype η] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

noncomputable def upperProjection : (η ⊕ ι → ℝ) →L[ℝ] (η → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

/-- Actual projection to the integrated lower block. -/
noncomputable def lowerProjection : (η ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)

/-- Block map (q,f) ↦ (Aq,Dq), including the actual forcing block. -/
noncomputable def extensionLinear (A : (η → ℝ) →L[ℝ] (η → ℝ))
    (D : (η → ℝ) →L[ℝ] (ι → ℝ)) : (η ⊕ ι → ℝ) →L[ℝ] (η ⊕ ι → ℝ) :=
  ContinuousLinearMap.pi fun p => match p with
    | Sum.inl i => (ContinuousLinearMap.proj i).comp (A.comp upperProjection)
    | Sum.inr j => (ContinuousLinearMap.proj j).comp (D.comp upperProjection)

noncomputable def extensionProcess (Q : ℝ≥0 → Ω → η → ℝ)
    (F : ℝ≥0 → Ω → ι → ℝ) : ℝ≥0 → Ω → η ⊕ ι → ℝ :=
  fun t ω => Sum.elim (Q t ω) (F t ω)

omit [Fintype η] [Fintype ι] in
lemma extensionLinear_upper (A : (η → ℝ) →L[ℝ] (η → ℝ))
    (D : (η → ℝ) →L[ℝ] (ι → ℝ)) (q : η → ℝ) (f : ι → ℝ) (i : η) :
    extensionLinear A D (Sum.elim q f) (Sum.inl i) = A q i := rfl

omit [Fintype η] [Fintype ι] in
lemma extensionLinear_lower (A : (η → ℝ) →L[ℝ] (η → ℝ))
    (D : (η → ℝ) →L[ℝ] (ι → ℝ)) (q : η → ℝ) (f : ι → ℝ) (j : ι) :
    extensionLinear A D (Sum.elim q f) (Sum.inr j) = D q j := rfl

omit [Fintype η] [Fintype ι] in
lemma extensionProcess_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (Q : ℝ≥0 → Ω → η → ℝ) (F : ℝ≥0 → Ω → ι → ℝ)
    (hQa : StronglyAdapted ℱ Q) (hFa : StronglyAdapted ℱ F) :
    StronglyAdapted ℱ (extensionProcess Q F) := by
  have hc : Continuous (fun p : (η → ℝ) × (ι → ℝ) => Sum.elim p.1 p.2) :=
    continuous_pi fun p => by
      cases p with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr j => exact (continuous_apply j).comp continuous_snd
  exact fun t => hc.comp_stronglyMeasurable ((hQa t).prodMk (hFa t))

omit [Fintype η] [Fintype ι] in
lemma extensionProcess_continuous
    (Q : ℝ≥0 → Ω → η → ℝ) (F : ℝ≥0 → Ω → ι → ℝ)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => extensionProcess Q F t ω) := by
  filter_upwards [hQc,hFc] with ω hq hf
  apply continuous_pi
  intro p
  cases p with
  | inl i => exact (continuous_apply i).comp hq
  | inr j => exact (continuous_apply j).comp hf

omit [Fintype η] [Fintype ι] in
/-- Two genuine coordinate canonical equations assemble into one homogeneous
linear equation. In particular, no integrability of the lower state is
assumed to construct this extension. -/
theorem extension_sde [Fintype α] [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (A : (η → ℝ) →L[ℝ] (η → ℝ)) (S : α → (η → ℝ) →L[ℝ] (η → ℝ))
    (D : (η → ℝ) →L[ℝ] (ι → ℝ)) (H : α → (η → ℝ) →L[ℝ] (ι → ℝ))
    (Q : ℝ≥0 → Ω → η → ℝ) (F : ℝ≥0 → Ω → ι → ℝ)
    (hQa : StronglyAdapted ℱ Q) (hFa : StronglyAdapted ℱ F)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (hQI : ∀ i T, (fun ω => Q T ω i-Q 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), A (Q r.toNNReal ω) i) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => S a (Q t ω) i)
        (linearCoordinate_adapted ℱ (S a) Q hQa i) (linearCoordinate_continuous (S a) Q hQc i) T ω)
    (hFI : ∀ j T, (fun ω => F T ω j-F 0 ω j-
      ∫ r in Ioc (0:ℝ) (T:ℝ), D (Q r.toNNReal ω) j) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => H a (Q t ω) j)
        (fun t => ((continuous_apply j).comp (H a).continuous).comp_stronglyMeasurable (hQa t))
        (hQc.mono fun _ hc => ((continuous_apply j).comp (H a).continuous).comp hc) T ω) :
    ∀ p T, (fun ω => extensionProcess Q F T ω p-extensionProcess Q F 0 ω p-
      ∫ r in Ioc (0:ℝ) (T:ℝ), extensionLinear A D (extensionProcess Q F r.toNNReal ω) p) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => extensionLinear (S a) (H a) (extensionProcess Q F t ω) p)
        (linearCoordinate_adapted ℱ (extensionLinear (S a) (H a)) _
          (extensionProcess_adapted ℱ Q F hQa hFa) p)
        (linearCoordinate_continuous (extensionLinear (S a) (H a)) _
          (extensionProcess_continuous Q F hQc hFc) p) T ω := by
  intro p T
  cases p with
  | inl i => exact hQI i T
  | inr j => exact hFI j T

end MatrixBougerol.ForcingPolynomialMoments
